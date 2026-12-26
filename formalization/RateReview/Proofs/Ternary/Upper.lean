module

public import RateReview.Proofs.Ternary.Pulse

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

def reserve (x : ℕ → ℕ) (k : ℕ) := (initial (fun i => 4*x i+10) k).sum

theorem reserve_tail (x k) : reserve x (k+1) = 4*x 0 + 10 + reserve (tail x) k := by
  rw [reserve,show k+1 = 1+k by omega,initial_add,List.sum_append]
  simp only [tail,add_comm 1,reserve]
  rfl

theorem reserve_congr (h : ∀ i < k, x i = y i) : reserve x k = reserve y k :=
  congrArg List.sum (initial_congr fun i hi => by rw [h i hi])

theorem reserve_mono (h : ∀ i < k, x i ≤ y i) : reserve x k ≤ reserve y k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hi := ih (fun i hi => h _ (by omega))
    simp only [reserve,initial_succ,List.sum_append,List.sum_singleton] at hi ⊢
    specialize h k (by omega)
    omega

theorem c_reserve (hx : Computable x) : Computable (reserve x) := by
  have hp : Primrec fun l : List ℕ => (l.map fun i => 4*i+10).sum := by fun_prop
  exact (hp.to_comp.comp (Slow.c_initial (f := fun _ => x) Computable.id
    (hx.comp .snd))).of_eq fun i => by rw [map_initial]; rfl

theorem triples (x a n) :
    total (word x) (3*a) (3*n) =
      2 * total (pulse (x 0)) a n + total (word (tail x)) a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,add _ (3*a) (3*n),ih,← Nat.mul_add,add _ _ n 1,add _ a n 1]
    have he : total (word x) (3*(a+n)) 3 =
        2 * sign (pulse (x 0) (a+n)) + sign (word (tail x) (a+n)) := by
      rw [add _ _ 2 1,add _ _ 1 1]
      simp only [one,first,second,third]; ring
    simp only [he,one]; ring

theorem left_bound (x : ℕ → ℕ) (n) :
    |total (word x) 0 n - total (word (tail x)) 0 (n/3)| ≤ 2*(x 0:ℝ) + 4 := by
  have he := triples x 0 (n/3)
  rw [mul_zero] at he
  have hh := total_le (word x) (3*(n/3)) (n%3)
  have hr : (n%3:ℕ) ≤ 2 := by omega
  have hw : total (word x) 0 n = total (word x) 0 (3*(n/3)) +
      total (word x) (3*(n/3)) (n%3) := by
    simpa only [zero_add,show 3*(n/3)+n%3=n by omega] using add (word x) 0 (3*(n/3)) (n%3)
  rw [hw,he,abs_le]
  have hz := abs_le.mp (bounded (x 0) 0 (n/3))
  have hm : ((n%3:ℕ):ℝ) ≤ 2 := by exact_mod_cast hr
  constructor <;> linarith [abs_le.mp hh]

theorem peel (x : ℕ → ℕ) (a n) :
    |total (word x) a n - total (word (tail x)) (a/3) ((a+n)/3-a/3)| ≤ 4*(x 0:ℝ)+8 := by
  rw [via_zero,via_zero (word (tail x)),Nat.add_sub_of_le (by omega),abs_le]
  constructor <;> linarith [abs_le.mp (left_bound x (a+n)),abs_le.mp (left_bound x a)]

theorem upper (x : ℕ → ℕ) (k a n) :
    |total (word x) a n| ≤ (n:ℝ)*tolerance k + reserve x k := by
  induction k generalizing x a n with
  | zero => simpa [tolerance,reserve,initial] using total_le (word x) a n
  | succ k ih =>
    have hh := ih (tail x) (a/3) ((a+n)/3-a/3)
    have hl : (2:ℝ)*(((a+n)/3-a/3:ℕ):ℝ) ≤ n+2 := by
      exact_mod_cast (show 2*((a+n)/3-a/3) ≤ n+2 by omega)
    have ht : tolerance k ≤ 1 := by simpa [tolerance] using Slow.tol_down (Nat.zero_le k)
    rw [reserve_tail,Slow.tol_half,abs_le]
    push_cast
    constructor <;> linarith [abs_le.mp (peel x a n),abs_le.mp hh,
      mul_le_mul_of_nonneg_right hl (tolerance_pos k).le]

end Ternary

end Attainable
end
