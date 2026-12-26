module

public import RateReview.Proofs.Signal.Clamp

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry


section Expressions

variable {X I : Type} {k : ℕ} {args : X → List ℝ} {f : ℕ → X → ℝ}

theorem expr_pow (h : Expr k args f) (m : ℕ) : Expr k args (fun n x => f n x ^ m) := by
  induction m with
  | zero => simpa using (expr_one (k := k) (args := args))
  | succ m ih => simp only [pow_succ]; exact ih.mul h

theorem expr_prod [Fintype I] {F : I → ℕ → X → ℝ} (h : ∀ i, Expr k args (F i)) :
    Expr k args (fun n x => ∏ i, F i n x) := by
  suffices ∀ s : Finset I, Expr k args (fun n x => ∏ i ∈ s, F i n x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (expr_one (k := k) (args := args))
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem expr_nat (m : ℕ) : Expr k args (fun _ _ => (m:ℝ)) :=
  (rational (m:ℚ)).eq fun _ _ => by simp

theorem expr_clamp (h : Expr k args f) (R) :
    Expr k args (fun n x => clamp R (f n x)) := by
  have hc : Expr k args (fun _ _ => (denom R)⁻¹) :=
    (rational (2*((R:ℚ)^2+1))⁻¹).eq fun _ _ => by simp [denom]
  simpa only [clamp,factor,div_eq_mul_inv] using
    h.mul (expr_pow (expr_one.add ((expr_one.sub h.sq).mul hc)) (R^2+1))

theorem expr_weigh (h : Expr k args f) (R b) :
    Expr k args (fun n x => weigh R (f n x) b) := by
  have hp : Expr k args (fun _ _ => pin b) :=
    (rational (if b then 1 else -1)).eq fun _ _ => by cases b <;> simp [pin]
  exact ((expr_one.add (hp.mul (expr_clamp h R))).mul (rational (1/2))).eq
    fun _ _ => by norm_num [weigh]; ring
end Expressions

variable {K : Type} [Fintype K] {R : ℕ} {x : K → ℝ}

def weight (R : ℕ) (x : K → ℝ) (a : K → Bool) := ∏ i, weigh R (x i) (a i)

theorem weight_exact (R : ℕ) (a b : K → Bool) :
    weight R (fun i => pin (a i)) b = if a = b then 1 else 0 := by
  unfold weight
  simp only [weigh_exact]
  split
  · next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sum_weight (R : ℕ) (x : K → ℝ) : ∑ a, weight R x a = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i b => weigh R (x i) b)]
  apply Finset.prod_eq_one
  intro i _
  simp [weigh,pin]
  ring

theorem weight_range (h : ∀ i, |x i| ≤ R) (a : K → Bool) :
    weight R x a ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (weigh_range (h i) _).1),
    Finset.prod_le_one₀ (fun i _ => (weigh_range (h i) _).1)
      (fun i _ => (weigh_range (h i) _).2)⟩

theorem weight_wrong (h : ∀ i, |x i| ≤ R) {a b : K → Bool}
    (ha : ∀ i, ReadsBit (x i) (a i)) (hne : a ≠ b) : weight R x b ≤ 3/4 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact le_trans (mul_le_of_le_one_left (weigh_range (h i) _).1
    (Finset.prod_le_one₀ (fun i _ => (weigh_range (h i) _).1)
      (fun i _ => (weigh_range (h i) _).2))) (weigh_wrong (h i) (ha i) hi)

theorem expr_weight {X : Type} {k : ℕ} {args : X → List ℝ} {f : ℕ → X → K → ℝ}
    (h : ∀ i, Expr k args (fun n x => f n x i)) (R a) :
    Expr k args (fun n x => weight R (f n x) a) :=
  expr_prod fun i => expr_weigh (h i) _ _

end Signal

end Attainable
end
