module

public import RateReview.Proofs.Range.Modulus
public import Mathlib.Analysis.Real.OfDigits

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


open scoped Topology

abbrev Column (d : ℕ) := Fin d → Bool
def binaryDigit (b : Bool) : Fin 2 := if b then 1 else 0
variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

variable {x : Vec d} {a : ℕ → Column d}

theorem ofDigits_term (f : ℕ → Bool) (n : ℕ) :
    Real.ofDigitsTerm (fun k => binaryDigit (f k)) n =
      if f n then tolerance (n+1) else 0 := by
  cases he : f n <;> simp [Real.ofDigitsTerm,binaryDigit,he,tolerance]

theorem binary_iff :
    BinaryName a x ↔ ∀ i, x i = Real.ofDigits (fun n => binaryDigit (a n i)) := by
  have h (i : Fin d) (n : ℕ) := ofDigits_term (fun k => a k i) n
  simp only [BinaryName,Real.ofDigits,h]

theorem exists_name (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1) : ∃ a, BinaryName a x := by
  let b (i : Fin d) := Real.digits (x i) 2
  refine ⟨fun n i => decide ((b i n).val = 1),binary_iff.mpr fun i => ?_⟩
  have he (t : Fin 2) : binaryDigit (decide (t.val = 1)) = t := by decide +revert
  simp only [he]
  exact (Real.ofDigits_digits (b := 2) (by decide) (hx i)).symm

def sumF (l : List Fraction) := l.foldr addF (0,0)

@[fun_prop] theorem pr_sumF : Primrec sumF := by unfold sumF; fun_prop

theorem sumF_eq (f : ℕ → Fraction) (n : ℕ) :
    (rat (sumF (initial f n)) : ℝ) = ∑ i ∈ Finset.range n, (rat (f i) : ℝ) := by
  have h (l : List Fraction) : (rat (sumF l) : ℝ) = (l.map fun q => (rat q : ℝ)).sum := by
    induction l with
    | nil => simp [sumF,rat]
    | cons q l ih =>
      change (rat (addF q (sumF l)) : ℝ) = _
      simp [ih]
  rw [h]
  induction n with
  | zero => simp [initial]
  | succ n ih => rw [initial_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,ih,Finset.sum_range_succ]

def blank (d : ℕ) : Column d := fun _ => false

def upperDigit (i : Fin d) (l : List (Column d)) : Fraction :=
  addF (sumF (initial (fun n => if get i (l.getD n (blank d)) then
    epsF (n+1) else (0,0)) l.length)) (epsF l.length)

@[fun_prop] theorem pr_upperDigit (i : Fin d) : Primrec (upperDigit i) := by
  unfold upperDigit
  fun_prop

theorem upperDigit_bounds (ha : BinaryName a x) (i : Fin d) (n : ℕ) :
    x i ≤ (rat (upperDigit i (initial a n)) : ℝ) ∧
    (rat (upperDigit i (initial a n)) : ℝ) ≤ x i + tolerance n := by
  let b := fun k => binaryDigit (a k i)
  let y := Real.ofDigits (fun k => b (k+n))
  have h : x i = (∑ k ∈ Finset.range n, Real.ofDigitsTerm b k) + tolerance n * y := by
    rw [binary_iff.mp ha i,Real.ofDigits_eq_sum_add_ofDigits _ n]
    simp [b,y,tolerance]
  have he : (rat (upperDigit i (initial a n)) : ℝ) =
      (∑ k ∈ Finset.range n, Real.ofDigitsTerm b k) + tolerance n := by
    rw [upperDigit,rat_addF,Rat.cast_add,length_initial,epsF_val,sumF_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [getD_initial (Finset.mem_range.mp hk)]
    unfold b get
    rw [ofDigits_term (fun j => a j i)]
    cases a k i <;> simp [show rat (0,0) = 0 by simp [rat]]
  have hy : 0 ≤ y := Real.ofDigits_nonneg _
  have hy' : y ≤ 1 := Real.ofDigits_le_one _
  rw [he,h]
  exact ⟨add_le_add_right (mul_le_of_le_one_right (tolerance_pos _).le hy') _,
    add_le_add_left (le_add_of_nonneg_right (mul_nonneg (tolerance_pos _).le hy)) _⟩

theorem upperDigit_lim (ha : BinaryName a x) (i : Fin d) :
    Tendsto (fun n => (rat (upperDigit i (initial a n)) : ℝ)) atTop (𝓝 (x i)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := x i)).add tolerance_zero)
    (fun n => (upperDigit_bounds ha i n).1) (fun n => (upperDigit_bounds ha i n).2)

end Necessity

end Attainable
end
