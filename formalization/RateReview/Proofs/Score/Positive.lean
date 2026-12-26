module

public import RateReview.Proofs.Score.Integral

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


variable {I A : Type} [Fintype I]

def doubled (V : I → ℤ) : I ⊕ I → ℚ := Sum.elim (fun i => V i) (fun i => -(V i : ℚ))

def expand (u : I → ℤ) : I ⊕ I → ℚ :=
  Sum.elim (fun i => max (u i : ℚ) 0) (fun i => max (-(u i : ℚ)) 0)

omit [Fintype I] in
theorem expand_nonneg (u : I → ℤ) (i) : 0 ≤ expand u i := by
  cases i <;> exact le_max_right _ _

theorem expand_eval (u V : I → ℤ) :
    eval (expand u) (doubled V) = (eval u V : ℤ) := by
  rw [eval,Fintype.sum_sum_type,← Finset.sum_add_distrib,eval,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [expand,doubled,Sum.elim_inl,Sum.elim_inr,Int.cast_mul,mul_neg,← sub_eq_add_neg,
    ← sub_mul]
  congr 1
  rcases le_total (u i : ℚ) 0 with h | h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

def block (M : Mat I ℤ) : Mat (I ⊕ I) ℚ :=
  Sum.elim (fun i => expand (M i)) (fun i => expand (-M i))

omit [Fintype I] in
theorem block_nonneg (M : Mat I ℤ) (i j) : 0 ≤ block M i j := by
  cases i <;> exact expand_nonneg ..

theorem block_apply (M : Mat I ℤ) (V : I → ℤ) :
    applyMat (block M) (doubled V) = doubled (applyMat M V) := by
  funext i
  cases i with
  | inl i => exact expand_eval _ _
  | inr i =>
    change eval (expand (-M i)) (doubled V) = -(eval (M i) V : ℤ)
    rw [expand_eval]
    simp [eval,Finset.sum_neg_distrib]

def scale {R : Type} [Semiring R] (t : R) (V : I → R) := fun i => t * V i

def scaleMat {R : Type} [Semiring R] (t : R) (M : Mat I R) := fun i => scale t (M i)

theorem scale_eval {R : Type} [CommSemiring R] (u v : R) (w x : I → R) :
    eval (scale u w) (scale v x) = (u*v) * eval w x := by
  rw [eval,eval,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold scale; ring

theorem block_scaled (M : Mat I ℤ) (V : I → ℤ) (u v : ℚ) :
    applyMat (scaleMat u (block M)) (scale v (doubled V)) =
      scale (u*v) (doubled (applyMat M V)) := by
  rw [← block_apply]
  exact funext fun i => scale_eval _ _ _ _

theorem feed_scaled (M : A → Mat I ℤ) (V : I → ℤ) (u v : ℚ) (l : List A) :
    feed (fun a => scaleMat u (block (M a))) (scale v (doubled V)) l =
      scale (u^l.length*v) (doubled (feed M V l)) := by
  induction l generalizing V v with
  | nil => simp [feed]
  | cons a l ih =>
    rw [feed,feed,List.foldl_cons,List.foldl_cons,block_scaled,← feed,← feed,ih,
      List.length_cons,pow_succ,mul_assoc]

theorem score_scaled (u v w : ℚ) (V h : I → ℤ) (M : A → Mat I ℤ) (l : List A) :
    eval (scale w (expand h))
      (feed (fun a => scaleMat u (block (M a))) (scale v (doubled V)) l) =
        w * (u^l.length*v) * (eval h (feed M V l) : ℤ) := by
  rw [feed_scaled,scale_eval,expand_eval]

end Score

end Attainable
end
