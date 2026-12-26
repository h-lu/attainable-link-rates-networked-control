module

public import RateReview.Proofs.LogCodes
public import RateReview.Proofs.ShortPeriod
public import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compact, well-ordered set of coded rates covering every tight finite interval.
A word with period m contributes a period mean minus a fixed correction divided by
its length, for each possible final partial period. We include the limit mean. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Burst

variable {P m n N : ℕ} {B g R x y : ℝ} {w : ℕ → ℝ}

structure SpectrumOK (P : ℕ) (B : ℝ) (S : Set ℝ) : Prop where
  compact : IsCompact S
  pwo : S.IsPWO
  coded : ∀ x ∈ S, Coded P B x

theorem SpectrumOK.union {ι : Type} {T : Set ι} (ht : T.Finite) {f : ι → Set ℝ}
    (h : ∀ i ∈ T, SpectrumOK P B (f i)) : SpectrumOK P B (⋃ i ∈ T, f i) := by
  refine ⟨ht.isCompact_biUnion (fun i hi => (h i hi).compact),?_,?_⟩
  · have hc : (⋃ i ∈ ht.toFinset, f i).IsPWO :=
      (ht.toFinset.isPWO_bUnion).mpr fun i hi => (h i (by simpa using hi)).pwo
    simpa using hc
  · intro a ha
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp ha
    exact (h i hi).coded _ hx

/-- A single convergent increasing sequence and its limit. -/
def branch (x y : ℝ) : Set ℝ :=
  insert x (range fun n : ℕ => x - max 0 y / (n+1 : ℝ))

theorem branch_ok (hx : Coded P B x) (hy : Coded P B y) : SpectrumOK P B (branch x y) := by
  let f (n : ℕ) := x - max 0 y / (n+1 : ℝ)
  have hpos : ∀ n : ℕ, 0 < (n+1 : ℝ) := fun n => by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hlim : Tendsto f atTop (nhds x) := by
    simpa [f] using (tendsto_const_nhds (x := x)).sub
      ((tendsto_const_nhds (x := max 0 y)).div_atTop ht)
  have hmono : Monotone f := by
    intro i j hij
    unfold f
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (le_max_left _ _) (hpos i)
      (add_le_add_left (by exact_mod_cast hij : (i : ℝ) ≤ j) _)
  refine ⟨hlim.isCompact_insert_range,?_,?_⟩
  · have hf := (isPWO_of_wellQuasiOrderedLE (univ : Set ℕ)).image_of_monotone hmono
    rw [image_univ] at hf
    exact hf.insert _
  · rintro z (rfl | ⟨k,rfl⟩)
    · exact hx
    have hc : Coded P B (max 0 y) := by
      rcases le_total 0 y with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]; exact Coded.zero _ _
    simpa using hx.sub (hc.div (k+1))

/-- Sums of at most N letters, including the empty word. -/
def totals (P : ℕ) : ℕ → Set ℝ
  | 0 => {0}
  | k+1 => insert 0 ((fun z : ℝ × ℝ => z.1 + z.2) '' (totals P k ×ˢ alphabetCosts P))

theorem totals_finite (P N : ℕ) : (totals P N).Finite := by
  induction N with
  | zero => exact finite_singleton _
  | succ k ih => exact ((ih.prod (alphabetCosts_finite P)).image _).insert _

theorem totals_coded (B : ℝ) (hx : x ∈ totals P N) : Coded P B x := by
  induction N generalizing x with
  | zero =>
    have : x = 0 := hx
    rw [this]; exact Coded.zero _ _
  | succ k ih =>
    rcases hx with rfl | ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    · exact Coded.zero _ _
    · exact (ih ha).add (alphabetCosts_coded B hb)

theorem block_mem_totals (hw : ∀ i, w i ∈ alphabetCosts P) (hn : n ≤ N) :
    blockCost w 0 n ∈ totals P N := by
  induction N generalizing n with
  | zero => simp [Nat.eq_zero_of_le_zero hn,totals]
  | succ k ih =>
    cases n with
    | zero => simp [totals]
    | succ n =>
      rw [blockCost_add,blockCost_one,zero_add]
      exact Or.inr ⟨(blockCost w 0 n,w n),⟨ih (by omega),hw n⟩,rfl⟩

def spectrum (P : ℕ) (B : ℝ) (N : ℕ) : Set ℝ :=
  insert 0 (⋃ m ∈ Iic N, ⋃ r ∈ Iic N, ⋃ a ∈ totals P N, ⋃ b ∈ totals P N,
    branch (a / m) (B + r * (a / m) - b))

theorem spectrum_ok (P : ℕ) (B : ℝ) (N : ℕ) : SpectrumOK P B (spectrum P B N) := by
  let f (m r : ℕ) (a b : ℝ) := branch (a / m) (B + r * (a / m) - b)
  have h : SpectrumOK P B (⋃ m ∈ Iic N, ⋃ r ∈ Iic N, ⋃ a ∈ totals P N, ⋃ b ∈ totals P N,
      f m r a b) := by
    apply SpectrumOK.union (finite_Iic _)
    intro m _
    apply SpectrumOK.union (finite_Iic _)
    intro r _
    apply SpectrumOK.union (totals_finite _ _)
    intro a ha
    apply SpectrumOK.union (totals_finite _ _)
    intro b hb
    have hc := (totals_coded B ha).div m
    exact branch_ok hc (((Coded.excess _ _).add (hc.nsmul r)).sub (totals_coded B hb))
  refine ⟨h.compact.insert 0,h.pwo.insert 0,?_⟩
  rintro a (rfl | ha)
  · exact Coded.zero _ _
  · exact h.coded _ ha

theorem periodic_decompose (hm : 0 < m) (h : ∀ i, m+i < n → w (m+i) = w i) :
    blockCost w 0 n = ((n : ℝ) - (n % m : ℕ)) * (blockCost w 0 m / m)
      + blockCost w 0 (n%m) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · simp [Nat.mod_eq_of_lt hn]
    have hle := Nat.le_of_not_lt hn
    have hi := ih (n-m) (by omega) (fun i hi => h _ (by omega))
    have he : blockCost w m (n-m) = blockCost w 0 (n-m) := by
      apply Finset.sum_congr rfl
      intro i hmem
      rw [zero_add]
      exact h i (by have := Finset.mem_range.mp hmem; omega)
    have hsplit := blockCost_add w 0 m (n-m)
    rw [zero_add, Nat.add_sub_of_le hle,he,hi,Nat.cast_sub hle] at hsplit
    rw [hsplit,Nat.mod_eq_sub_mod hle]
    have hcancel : (m : ℝ) * (blockCost w 0 m / m) = blockCost w 0 m :=
      mul_div_cancel₀ _ (by positivity)
    linarith

theorem tight_mem_spectrum (hw : ∀ i, w i ∈ alphabetCosts P) (hs : Separated g w)
    (h : B < g) (hn : 0 < n) (hb : ∀ k ≤ n, debt w R k ∈ Icc 0 B)
    (he : debt w R n = B) : R ∈ spectrum P B (cells B g) := by
  obtain ⟨m,hm,hmn,hN,hper⟩ := short_period hs h hn hb
  let μ := blockCost w 0 m / m
  let r := n % m
  have hr : r < m := Nat.mod_lt _ hm
  have hr' := hr.le.trans hmn
  have hμ : R ≤ μ := by
    apply (le_div_iff₀ (by positivity : 0 < (m : ℝ))).mpr
    have h₁ := (hb m hmn).1
    unfold debt at h₁
    linarith
  have hd : 0 ≤ B + r * μ - blockCost w 0 r := by
    have h₁ := (hb _ hr').2
    unfold debt at h₁
    linarith [mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
  refine Or.inr (mem_iUnion₂.mpr ⟨m,hN,mem_iUnion₂.mpr ⟨r,hr.le.trans hN,
    mem_iUnion₂.mpr ⟨_,block_mem_totals hw hN,mem_iUnion₂.mpr
      ⟨_,block_mem_totals hw (hr.le.trans hN),Or.inr ⟨n-1,?_⟩⟩⟩⟩⟩)
  change μ - max 0 (B + r * μ - blockCost w 0 r) / (((n-1 : ℕ) : ℝ)+1) = R
  rw [max_eq_right hd,← Nat.cast_add_one,Nat.sub_add_cancel hn,sub_eq_iff_eq_add]
  have hper' : blockCost w 0 n = ((n : ℝ) - r) * μ + blockCost w 0 r :=
    periodic_decompose hm hper
  unfold debt at he
  rw [← sub_eq_iff_eq_add',eq_div_iff (by positivity : (n : ℝ) ≠ 0)]
  linarith

end Burst

end Attainable
end
