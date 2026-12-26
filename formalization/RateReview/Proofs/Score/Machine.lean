module

public import RateReview.Proofs.Score.Positive

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


variable {I A : Type} [Fintype I]

theorem small {J : Type} [Finite J] (f : J → ℚ) {b : ℚ} (hb : 0 < b) :
    ∃ u : ℚ, 0 < u ∧ ∀ j, u * f j ≤ b := by
  obtain ⟨c,hc⟩ := (finite_range f).bddAbove
  have h : 0 < max 1 c := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨b / max 1 c,div_pos hb h,fun j => ?_⟩
  calc
    _ ≤ b / max 1 c * max 1 c := mul_le_mul_of_nonneg_left
      ((hc (mem_range_self j)).trans (le_max_right ..)) (div_pos hb h).le
    _ = _ := div_mul_cancel₀ _ h.ne'

structure Machine (I A : Type) [Fintype I] (b : ℚ) where
  V : I → ℚ
  M : Option A → Mat I ℚ
  plus : I → ℚ
  minus : I → ℚ
  bounded : ∀ i, |V i| ≤ 1
  mono : ∀ a i j, 0 ≤ M a i j
  rows : ∀ a i, ∑ j, M a i j ≤ b
  plus_nonneg : ∀ j, 0 ≤ plus j
  plus_sum : ∑ j, plus j ≤ b
  minus_nonneg : ∀ j, 0 ≤ minus j
  minus_sum : ∑ j, minus j ≤ b
  strict : ∀ n l, eval plus (feed M V (tape n l)) ≠ 0
  opposite : ∀ n l, eval minus (feed M V (tape n l)) = -eval plus (feed M V (tape n l))
  correct : ∀ n, (∃ l, 0 < eval plus (feed M V (tape n l))) ↔ Halts n

theorem construct (D : Integral) {b : ℚ} (hb : 0 < b) :
    Nonempty (Machine (D.I ⊕ D.I) D.A b) := by
  let J := D.I ⊕ D.I
  obtain ⟨u,hu,hu'⟩ := small (fun z : Option D.A × J => ∑ j, block (D.M z.1) z.2 j) hb
  obtain ⟨v,hv,hv'⟩ := small (fun i => |doubled D.V i|) (show (0 : ℚ) < 1 from zero_lt_one)
  obtain ⟨w,hw,hw'⟩ := small (fun a : Bool => ∑ j, expand (if a then D.h else -D.h) j) hb
  let M a := scaleMat u (block (D.M a))
  let V := scale v (doubled D.V)
  let h := scale w (expand D.h)
  let h' := scale w (expand (-D.h))
  have hp (l : List (Option D.A)) : 0 < w * (u^l.length*v) := by positivity
  have he (n) (l : List D.A) :
      eval h (feed M V (tape n l)) =
        w * (u^(tape n l).length*v) * (signedScore D.V D.M D.h n l : ℚ) :=
    score_scaled u v w D.V D.h D.M _
  refine ⟨⟨V,M,h,h',fun i => ?_,fun a i j => ?_,fun a i => ?_,fun j => ?_,?_,
    fun j => ?_,?_,fun n l => ?_,fun n l => ?_,fun n => ?_⟩⟩
  · unfold V scale
    rw [abs_mul,abs_of_pos hv]
    exact hv' i
  · exact mul_nonneg hu.le (block_nonneg ..)
  · simpa only [M,scaleMat,scale,Finset.mul_sum] using hu' (a,i)
  · exact mul_nonneg hw.le (expand_nonneg ..)
  · simpa only [h,scale,Finset.mul_sum,ite_true] using hw' true
  · exact mul_nonneg hw.le (expand_nonneg ..)
  · simpa only [h',scale,Finset.mul_sum,Bool.false_eq_true,ite_false] using hw' false
  · rw [he]
    exact mul_ne_zero (hp _).ne' (Int.cast_ne_zero.mpr (D.strict n l))
  · unfold h' h M V
    rw [score_scaled,score_scaled]
    simp [eval,Finset.sum_neg_distrib]
  · rw [← D.correct n]
    refine exists_congr fun l => ?_
    rw [he,mul_pos_iff_of_pos_left (hp _),Int.cast_pos]

theorem exists_machine {b : ℚ} (hb : 0 < b) :
    ∃ I A : Type, ∃ _ : Fintype I, ∃ _ : Fintype A, Nonempty A ∧ Nonempty (Machine I A b) := by
  obtain ⟨D⟩ := exists_integral
  exact ⟨_,_,inferInstance,inferInstance,D.hasLetter,construct D hb⟩

end Score

end Attainable
end
