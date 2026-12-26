module

public import RateReview.Proofs.Rhythm.Band

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rhythm
open Effective QE Grid Necessity Reel

variable {d : ℕ} {i : Fin d} {k m t n a : ℕ} {q : RatVec d}

abbrev Tape (d : ℕ) := ℕ → Output d
abbrev Amount := ℕ → ℕ
def charge (f : Tape d) (i : Fin d) (t : ℕ) := cost i (f t)
def total (f : Tape d) (n : ℕ) (i : Fin d) := blockCost (charge f i) 0 n

def Cap (f : Tape d) (x : Vec d) (B : Amount) :=
  ∀ k i a n, blockCost (charge f i) a n ≤ n * (x i + tolerance k) + B k

def Achieves (X : Kind) (f : Tape d) (x : Vec d) :=
  ∃ B, Cap f x B ∧ (X = .D → Computable B)

variable {x : Vec d} {f g : Tape d} {B : Amount} {X : Kind}

theorem pay (h : m*2^k ≤ n) : (m:ℝ) ≤ n * tolerance k := by
  unfold tolerance
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem charge_le (f : Tape d) (i a n) : blockCost (charge f i) a n ≤ n := by
  simpa only [mul_one] using blockCost_le (c := charge f i)
    (fun t => (cost_unit i (f t)).2) a n

theorem Cap.mono {y} (hf : Cap f x B) (h : x ≤ y) : Cap f y B := by
  intro k i a n
  exact (hf k i a n).trans (by gcongr; exact h i)

theorem Achieves.mono {y} (hf : Achieves X f x) (h : x ≤ y) : Achieves X f y :=
  hf.imp fun _ he => ⟨he.1.mono h,he.2⟩

theorem Cap.shift (hf : Cap f x B) (h : ∀ t, g t = f (m+t)) : Cap g x B := by
  intro k i a n
  rw [block_eq (g := charge f i) (b := m+a)
    (fun t _ => by simp only [charge,h,add_assoc])]
  exact hf k i _ n

theorem paste_one (hx : 0 ≤ x) {C : ℕ}
    (hf : ∀ a n, m ≤ a → blockCost (charge f i) a n ≤ n * (x i + tolerance k) + C) :
    blockCost (charge f i) a n ≤ n * (x i + tolerance k) + ↑(C+m : ℕ) := by
  have hh : 0 ≤ x i + tolerance k := add_nonneg (hx _) (tolerance_pos k).le
  push_cast
  rcases le_or_gt (a+n) m with hu|hu
  · have hl : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    linarith [charge_le f i a n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh,
      Nat.cast_nonneg (α := ℝ) C]
  rcases le_or_gt m a with ha|ha
  · linarith [hf a n ha,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha.le
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
  rw [blockCost_add,Nat.cast_add]
  have hl : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
  linarith [charge_le f i a j,hf (a+j) s hj.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh]

theorem Cap.paste (hx : 0 ≤ x)
    (hf : ∀ k i a n, m ≤ a → blockCost (charge f i) a n ≤ n * (x i + tolerance k) + B k) :
    Cap f x fun k => B k+m :=
  fun k i _ _ => paste_one hx (hf k i)

theorem Achieves.prepend (hx : 0 ≤ x) (hg : Achieves X g x) (h : ∀ t, g t = f (m+t)) :
    Achieves X f x := by
  obtain ⟨B,hg,hB⟩ := hg
  refine ⟨_,Cap.paste (f := f) (B := B) (m := m) hx ?_,
    fun h => PR.nadd.to_comp.comp ((hB h).pair (.const _))⟩
  intro k i a n ha
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [← block_eq (f := charge g i) (a := t) (fun j _ => by simp only [charge,h,add_assoc])]
  exact hg k i t n

theorem Cap.test (hf : Cap f x B) {r : ℝ}
    (hu : ∀ n : ℕ, n*r ≤ blockCost (charge f i) m n) : r ≤ x i := by
  have ht := tendsto_const_nhds (x := x i) |>.add tolerance_zero
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards with k
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (B k / (r-(x i+tolerance k)))
  change x i + tolerance k < r at h
  linarith [hu n,hf k i m n,(div_lt_iff₀ (by linarith : 0 < r-(x i+tolerance k))).mp hn]

end Rhythm

end Attainable
end
