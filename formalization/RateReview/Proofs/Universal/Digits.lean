module

public import RateReview.Proofs.Universal.Closed

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Universal
open Effective Grid

open MeasureTheory PolishSpace
open scoped Topology

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ}

open Necessity

def value (a : Bits) := Real.ofDigits (binaryDigit ∘ a)

theorem nonneg (a) : 0 ≤ value a := Real.ofDigits_nonneg _
theorem le_one (a) : value a ≤ 1 := Real.ofDigits_le_one _

theorem values {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : ∃ a, value a = r := by
  obtain ⟨f,_,rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hr
  have he (u : Fin 2) : binaryDigit (decide (u.val = 1)) = u := by decide +revert
  exact ⟨fun i => decide ((f i).val = 1),congrArg Real.ofDigits (funext fun i => he (f i))⟩

theorem continuous_value : Continuous value := by
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  exact fun i => (continuous_of_discreteTopology (f := binaryDigit)).comp (continuous_apply _)

def tail (a : Bits) (n : ℕ) := value (fun i => a (i+n))

theorem tail_eq (a n) : 2 * tail a n = (if a n then 1 else 0) + tail a (n+1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => binaryDigit (a (i+n))) 1
  rw [Finset.sum_range_one,ofDigits_term (fun i => a (i+n)),Nat.zero_add] at h
  simp only [Nat.cast_ofNat,pow_one,add_assoc,add_comm 1 n] at h
  unfold tail value
  simp only [Function.comp_def]
  rw [h]
  cases a n <;> norm_num [tolerance] <;> ring

def weave (a b : Bits) : Bits := fun i => if i%2=0 then a (i/2) else b (i/2)
def marker (i : ℕ) := decide (i%2=1)
def pad (a : Bits) := weave a marker

@[simp] theorem even (a b n) : weave a b (2*n) = a n := by simp [weave]
@[simp] theorem odd (a b n) : weave a b (2*n+1) = b n := by
  simp [weave,show (2*n+1)/2=n by omega]

theorem injective_weave (h : weave a b = weave c z) : a = c ∧ b = z := by
  constructor
  · funext i; simpa using congrFun h (2*i)
  funext i; simpa using congrFun h (2*i+1)

theorem continuous_weave : Continuous (fun p : Bits × Bits => weave p.1 p.2) := by
  apply continuous_pi
  intro i; unfold weave
  split
  · exact (continuous_apply _).comp continuous_fst
  exact (continuous_apply _).comp continuous_snd

theorem continuous_pad : Continuous pad :=
  continuous_weave.comp (continuous_id.prodMk continuous_const)

theorem tail_zero (h : tail a n = 0) (hn : n ≤ k) : a k = false ∧ tail a (k+1) = 0 := by
  have hh : tail a k = 0 := by
    induction k,hn using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      have hi := tail_eq a k
      have hu : 0 ≤ tail a (k+1) := nonneg _
      split at hi <;> linarith
  have hi := tail_eq a k
  have hu : 0 ≤ tail a (k+1) := nonneg _
  cases ha : a k <;> simp [ha] at hi ⊢ <;> linarith

theorem tail_one (h : tail a n = 1) (hn : n ≤ k) : a k = true := by
  have hh : tail a k = 1 := by
    induction k,hn using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      have hi := tail_eq a k
      have hu : tail a (k+1) ≤ 1 := le_one _
      split at hi <;> linarith
  have hi := tail_eq a k
  have hu : tail a (k+1) ≤ 1 := le_one _
  split at hi
  · assumption
  linarith

theorem middle (a n) : 0 < tail (pad a) n ∧ tail (pad a) n < 1 := by
  constructor
  · apply lt_of_le_of_ne (nonneg _)
    intro h
    have := (tail_zero h.symm (show n ≤ 2*(2*n+1)+1 by omega)).1
    simp [pad,marker] at this
  apply lt_of_le_of_ne (le_one _)
  intro h
  have := tail_one h (show n ≤ 2*(2*n)+1 by omega)
  simp [pad,marker] at this

theorem precise (h : value (pad a) = value b) : pad a = b := by
  have aux (i : ℕ) (he : tail (pad a) i = tail b i) :
      pad a i = b i ∧ tail (pad a) (i+1) = tail b (i+1) := by
    have ht := tail_eq (pad a) i
    have hu := tail_eq b i
    have hb : 0 ≤ tail b (i+1) := nonneg _
    have hb' : tail b (i+1) ≤ 1 := le_one _
    have hv := middle a (i+1)
    cases ha : pad a i <;> cases hc : b i <;> simp [ha,hc] at ht hu ⊢ <;> linarith
  funext i
  apply (aux i _).1
  induction i with
  | zero => exact h
  | succ i ih => exact (aux i ih).2

end Universal

end Attainable
end
