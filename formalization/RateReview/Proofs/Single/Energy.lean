module

public import RateReview.Proofs.Single.Poly

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score


open Cell
variable {I : Type} [Fintype I]

def weight (I : Type) [Fintype I] : ℚ := (Fintype.card I + 1 : ℚ)⁻¹
def total (I : Type) [Fintype I] : ℚ := weight I * Fintype.card I

def limit (I : Type) [Fintype I] : ℚ :=
  100*2^2 + 1004^2 + 1002^2 + 12^2 + total I * 4^2

def energy (x : Space I) := 100 * x fresh ^ 2 + (x raw - x quote)^2 +
  x quote ^ 2 + x mark ^ 2 + (weight I : ℝ) * ∑ i, x (store i)^2

def round (x : Space I) := energy x ≤ (limit I : ℝ)

theorem energy_quad (I : Type) [Fintype I] : RationalQuad (energy (I := I)) := by
  have h := (((((quad_coord (I := Cell I) fresh).scale 100).add (quad_diff raw quote)).add
    (quad_coord quote)).add (quad_coord mark)).add
      ((quad_sum (fun i x => x (store i)^2) (fun _ => quad_coord _)).scale (weight I))
  exact h.of_eq fun x => by norm_num [energy]

theorem weight_pos (I : Type) [Fintype I] : 0 < (weight I : ℝ) := by
  unfold weight
  positivity

theorem total_nonneg (I : Type) [Fintype I] : 0 ≤ (total I : ℝ) := by
  unfold total weight
  positivity

theorem total_le (I : Type) [Fintype I] : (total I : ℝ) ≤ 1 := by
  rw [total,weight,Rat.cast_mul,Rat.cast_inv,inv_mul_le_iff₀ (by positivity)]
  push_cast
  linarith

theorem limit_range (I : Type) [Fintype I] :
    2012500 ≤ (limit I : ℝ) ∧ (limit I : ℝ) ≤ 2013000 := by
  unfold limit
  push_cast
  constructor <;> linarith [total_nonneg I,total_le I]

theorem payload_le (x : Space I) (i : I) :
    x (store i)^2 ≤ ∑ j, x (store j)^2 :=
  Finset.single_le_sum (f := fun j => x (store j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem energy_nonneg (x : Space I) : 0 ≤ (weight I : ℝ) * ∑ i, x (store i)^2 :=
  mul_nonneg (weight_pos I).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_pos (x : Space I) (hx : x ≠ 0) : 0 < energy x := by
  by_contra! h
  unfold energy at h
  have ha := sq_nonneg (x fresh)
  have hb := sq_nonneg (x raw - x quote)
  have hz := sq_nonneg (x quote)
  have hd := sq_nonneg (x mark)
  have hw := energy_nonneg x
  apply hx
  funext i
  change x i = 0
  cases i with
  | fresh => nlinarith
  | quote => nlinarith
  | mark => nlinarith
  | raw =>
    have : x quote = 0 := by nlinarith
    nlinarith
  | store i =>
    have h₀ : (∑ j, x (store j)^2) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (weight_pos I)
    nlinarith [payload_le x i]

theorem round_compact (I : Type) [Fintype I] : IsCompact {x : Space I | round x} := by
  apply compact_cube (K := 5000000 + 2013000 / (weight I : ℝ))
    (isClosed_le (energy_quad I).continuous continuous_const)
  intro x hx i
  have h := (show energy x ≤ (limit I : ℝ) from hx).trans (limit_range I).2
  unfold energy at h
  have ha := sq_nonneg (x fresh)
  have hb := sq_nonneg (x raw - x quote)
  have hz := sq_nonneg (x quote)
  have hd := sq_nonneg (x mark)
  have hw := energy_nonneg x
  have ht : 0 < 2013000 / (weight I : ℝ) := div_pos (by norm_num) (weight_pos I)
  have h' (y : ℝ) : |y| ≤ y^2 + 1 := by rw [abs_le]; constructor <;> nlinarith
  cases i with
  | fresh => linarith [h' (x fresh)]
  | quote => linarith [h' (x quote)]
  | mark => linarith [h' (x mark)]
  | raw =>
    have he := abs_sub_le (x raw) (x quote) 0
    simp only [sub_zero] at he
    linarith [h' (x raw - x quote),h' (x quote)]
  | store i =>
    have h₀ : ∑ j, x (store j)^2 ≤ 2013000 / (weight I : ℝ) := by
      rw [le_div_iff₀ (weight_pos I),mul_comm]
      linarith
    linarith [h' (x (store i)),payload_le x i]

theorem round_small (x : Space I) (h : round x) : |x fresh| ≤ 150 := by
  have hh := h.trans (limit_range I).2
  unfold energy at hh
  nlinarith [energy_nonneg x,sq_nonneg (x raw - x quote),sq_nonneg (x quote),
    sq_nonneg (x mark),sq_abs (x fresh)]

end Single

end Attainable
end
