module

public import RateReview.Proofs.Spectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Minimum nonnegative rate of an infinite calendar at prescribed excess. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Burst

def ratio (w : ℕ → ℝ) (B : ℝ) (a n : ℕ) := (blockCost w a n - B) / n

def thresholds (w : ℕ → ℝ) (B : ℝ) : Set ℝ :=
  insert 0 {r | ∃ a n : ℕ, 0 < n ∧ r = ratio w B a n}

def minimumRate (w : ℕ → ℝ) (B : ℝ) := sSup (thresholds w B)

variable {P a n : ℕ} {B g M R : ℝ} {w : ℕ → ℝ}

theorem ratio_le (hn : 0 < n) :
    ratio w B a n ≤ R ↔ blockCost w a n ≤ n * R + B := by
  rw [ratio,div_le_iff₀ (by positivity : 0 < (n : ℝ)),sub_le_iff_le_add,mul_comm R]

theorem thresholds_bdd (hB : 0 ≤ B) (hw : ∀ i, w i ≤ M) :
    BddAbove (thresholds w B) := by
  refine ⟨max 0 M,?_⟩
  rintro _ (rfl | ⟨a,n,hn,rfl⟩)
  · exact le_max_left _ _
  · exact ((ratio_le hn).mpr ((blockCost_le hw a n).trans
      (le_add_of_nonneg_right hB))).trans (le_max_right _ _)

theorem minimumRate_le (hB : 0 ≤ B) (hw : ∀ i, w i ≤ M) :
    minimumRate w B ≤ R ↔ 0 ≤ R ∧
      ∀ a n : ℕ, 0 < n → blockCost w a n ≤ n * R + B := by
  rw [minimumRate,csSup_le_iff (thresholds_bdd hB hw) (insert_nonempty _ _)]
  constructor
  · intro h
    exact ⟨h 0 (Or.inl rfl),fun a n hn =>
      (ratio_le hn).mp (h _ (Or.inr ⟨a,n,hn,rfl⟩))⟩
  · rintro ⟨hr,hw⟩ _ (rfl | ⟨a,n,hn,rfl⟩)
    · exact hr
    · exact (ratio_le hn).mpr (hw a n hn)

theorem block_shift (w : ℕ → ℝ) (a i n : ℕ) :
    blockCost (fun t => w (a+t)) i n = blockCost w (a+i) n := by
  simp only [blockCost,add_assoc]

/-- Maximize over all subintervals in a finite prefix. The bounds for a prefix
and its complementary suffix force every prefix excess into the same closed interval. -/
theorem maximize (hB : 0 ≤ B) (hn : 0 < n) (w : ℕ → ℝ) (a : ℕ) :
    ∃ b m : ℕ, 0 < m ∧ ratio w B a n ≤ ratio w B b m ∧
      (∀ k ≤ m, debt (fun t => w (b+t)) (ratio w B b m) k ∈ Icc 0 B) ∧
      debt (fun t => w (b+t)) (ratio w B b m) m = B := by
  let l := a+n
  let S := ((Finset.range (l+1)) ×ˢ Finset.Icc 1 l).filter fun z : ℕ × ℕ => z.1+z.2 ≤ l
  have hS (b m : ℕ) : (b,m) ∈ S ↔ 0 < m ∧ b+m ≤ l := by
    simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
    omega
  have ha : (a,n) ∈ S := (hS _ _).mpr ⟨hn,le_rfl⟩
  obtain ⟨⟨b,m⟩,hb,hmx⟩ := S.exists_max_image (fun z => ratio w B z.1 z.2) ⟨_,ha⟩
  obtain ⟨hm,hml⟩ := (hS _ _).mp hb
  let r := ratio w B b m
  have hsub (i j : ℕ) (hij : i+j ≤ l) : blockCost w i j ≤ j * r + B := by
    cases j with
    | zero => simpa using hB
    | succ j => exact (ratio_le (Nat.succ_pos j)).mp (hmx _ ((hS _ _).mpr ⟨by omega,hij⟩))
  have he : blockCost w b m - (m : ℝ) * r = B := by
    unfold r ratio
    rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
    ring
  refine ⟨b,m,hm,hmx _ ha,?_,by simpa only [debt,block_shift,add_zero] using he⟩
  intro k hk
  have hp := hsub b k (by omega)
  have hs := hsub (b+k) (m-k) (by omega)
  rw [Nat.cast_sub hk] at hs
  have hsum := blockCost_add w b k (m-k)
  rw [Nat.add_sub_of_le hk] at hsum
  rw [debt,block_shift,add_zero]
  change blockCost w b k - (k : ℝ) * r ∈ Icc 0 B
  constructor <;> linarith

theorem minimumRate_mem (hw : ∀ i, w i ∈ alphabetCosts P) (hs : Separated g w)
    (hB : 0 ≤ B) (hg : B < g) :
    minimumRate w B ∈ spectrum P B (cells B g) := by
  let S := spectrum P B (cells B g)
  let T := thresholds w B ∩ S
  have hc : IsCompact S := (spectrum_ok _ _ _).compact
  have ht : T.Nonempty := ⟨0,Or.inl rfl,Or.inl rfl⟩
  have hbd : BddAbove T := hc.bddAbove.mono inter_subset_right
  have hcof : ∀ x ∈ thresholds w B, ∃ y ∈ T, x ≤ y := by
    rintro x (rfl | ⟨a,n,hn,rfl⟩)
    · exact ⟨0,⟨Or.inl rfl,Or.inl rfl⟩,le_rfl⟩
    obtain ⟨b,m,hm,hle,h,h'⟩ := maximize hB hn w a
    have hsep : Separated g (fun t => w (b+t)) := fun i j => hs _ _
    exact ⟨_,⟨Or.inr ⟨b,m,hm,rfl⟩,tight_mem_spectrum (fun _ => hw _) hsep hg hm h h'⟩,hle⟩
  have he : minimumRate w B = sSup T := by
    have hb : ∀ x ∈ thresholds w B, x ≤ sSup T := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := hcof _ hx
      exact hxy.trans (le_csSup hbd hy)
    exact le_antisymm (csSup_le (insert_nonempty _ _) hb)
      (csSup_le ht fun _ hy => le_csSup ⟨sSup T,fun _ hx => hb _ hx⟩ hy.1)
  rw [he]
  exact closure_minimal inter_subset_right hc.isClosed (csSup_mem_closure ht hbd)

variable {p : Plant} {s : Protocol p} {r : Budget p}

def floorVector (s : Protocol p) (B : ℝ) : Budget p :=
  fun e => minimumRate (cost s e) B

theorem floorVector_le (hl : Legal p s) (hB : 0 ≤ B) :
    floorVector s B ≤ r ↔ 0 ≤ r ∧ Bucket s r B := by
  constructor
  · intro h
    have h' := fun e => (minimumRate_le hB (hl.cost_le e)).mp (h e)
    exact ⟨fun e => (h' e).1,fun e => (h' e).2⟩
  · rintro ⟨hr,hb⟩ e
    exact (minimumRate_le hB (hl.cost_le e)).mpr ⟨hr e,hb e⟩

theorem floorVector_mem (hl : Legal p s) (hp : CommonPeak p P)
    (hB : 0 ≤ B) (hg : B < gap P) (e : Edge p) :
    floorVector s B e ∈ spectrum P B (cells B (gap P)) :=
  minimumRate_mem (cost_mem hp hl e) (cost_separated hp hl e) hB hg

end Burst

end Attainable
end
