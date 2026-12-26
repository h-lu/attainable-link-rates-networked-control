module

public import RateReview.Proofs.Single.Energy

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score


open Cell
variable {I : Type} [Fintype I]

theorem sq_bound {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) h _

theorem energy_le (x : Space I) {a b z d y : ℝ}
    (ha : |x fresh| ≤ a) (hb : |x raw - x quote| ≤ b) (hz : |x quote| ≤ z)
    (hd : |x mark| ≤ d) (hy : ∀ i, |x (store i)| ≤ y) :
    energy x ≤ 100*a^2 + b^2 + z^2 + d^2 + (total I : ℝ)*y^2 := by
  have hw : (weight I : ℝ) * ∑ i, x (store i)^2 ≤ (total I : ℝ)*y^2 := by
    rw [total,Rat.cast_mul,Rat.cast_natCast,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (weight_pos I).le
    simpa using (Finset.sum_le_card_nsmul Finset.univ (fun i => x (store i)^2)
      (y^2) (fun i _ => sq_bound (hy i)))
  unfold energy
  linarith [sq_bound ha,sq_bound hb,sq_bound hz,sq_bound hd]

theorem round_active (x : Space I) (h : Active x) : round x := by
  have he := energy_le x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  unfold slack at he
  apply he.trans
  unfold limit
  push_cast
  linarith [total_le I]

theorem round_start (b : Bool) : round (startAt (I := I) b) := by
  apply round_active
  norm_num [Active,slack,startAt,space]

theorem round_wrong (x : Space I) (h : 1010 ≤ |x raw - x quote|) (hz : 1000 ≤ |x quote|) :
    ¬round x := by
  intro hr
  have hh := hr.trans (limit_range I).2
  unfold energy at hh
  nlinarith [sq_abs (x raw - x quote),sq_abs (x quote),sq_nonneg (x fresh),sq_nonneg (x mark),
    energy_nonneg x]

theorem round_corner (a b : Bool) (r : ℝ) (hr : 0 < r) : ¬round (corner (I := I) a b r) := by
  have ha : (sign a * 2)^2 = 2^2 := by cases a <;> norm_num [sign]
  have hb : (-sign b * 2 - sign b * 1002)^2 = 1004^2 := by cases b <;> norm_num [sign]
  have hz : (sign b * 1002)^2 = 1002^2 := by cases b <;> norm_num [sign]
  simp only [round,energy,corner,space,ha,hb,hz,limit,total,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  linarith [sq_nonneg r]

open scoped Topology

theorem round_last (I : Type) [Fintype I] (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ ε, 0 < ε ∧ ∀ x : Space I, Last x d ε → round x := by
  let f (ε : ℝ) := 100*(2+ε)^2 + (1004+2*ε)^2 + (1002+ε)^2 + (12-d+ε)^2 +
    (total I : ℝ)*(4+ε)^2
  have hc : Continuous f := by unfold f; fun_prop
  have hf : f 0 < (limit I : ℝ) := by
    unfold f limit
    push_cast
    nlinarith
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < (limit I : ℝ) :=
    (hc.continuousAt.eventually (gt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,h'⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨ε,h',fun x hx => ?_⟩
  exact (energy_le x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2).trans hε.le

def roundBody (I : Type) [Fintype I] : Body I where
  ok := round
  closed := round_compact I
  formula _ _ hx := ((energy_quad I).test hx).le (rational (limit I))
  start := round_start
  small := round_small
  active := round_active
  last := round_last I
  separate := round_wrong
  reject := round_corner

end Single

end Attainable
end
