module

public import RateReview.Proofs.Geometry.Ellipsoid

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


open Label
variable {S : Layout}
namespace Scale

variable (D : Scale S) {x : Space S} {δ s : ℝ}

theorem abs_sq {x b : ℝ} (h : |x| ≤ b) : x^2 ≤ b^2 :=
  by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h _

theorem grow {b : ℝ} (h : 0 ≤ δ) (h' : δ ≤ 1) :
    (b+δ)^2 ≤ b^2 + (2*b+1)*δ := by nlinarith

def loss (W : ℚ) :=
  (W:ℝ)*count S.F*5 + count S.M*(2*S.H+5 : ℝ) +
    count S.J*((D.b:ℝ)*5 + count S.V * (2*S.H+5 : ℝ) + D.a * (count S.V * (S.H+3:ℝ))) +
    count S.Y * 17

theorem loss_nonneg {W : ℚ} (hw : D.Big W) : 0 ≤ D.loss W := by
  have h1 := D.a_pos
  have h2 := D.b_pos
  have h3 := zero_lt_one.trans_le hw.1
  unfold loss count
  positivity

theorem good_events (hd : 0 ≤ δ) (hu : δ ≤ 1) (h : Good x δ s) (j : S.J) :
    D.charge x j ≤ D.b * (4 + 5*δ) +
      count S.V * ((S.H+2 : ℝ)^2 + (2*S.H+5:ℝ)*δ) +
      D.a * (count S.V * (S.H+3:ℝ)) * δ := by
  have he : - (count S.V * (S.H+3:ℝ)) ≤ sumGate x j := by
    have hl : count S.V * (-(S.H+3:ℝ)) ≤ sumGate x j :=
      all_lower (f := fun v => x (gate j v)) fun v => by linarith [(abs_le.mp (h.events j v)).1]
    rwa [mul_neg] at hl
  have hs : (2+x (aux j)) * sumGate x j ≤ count S.V * (S.H+3:ℝ) * δ := by
    have ha := (abs_le.mp (h.selectors j)).1
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2+x (aux j)+δ by linarith)
      (show sumGate x j ≤ 0 by linarith [h.disabled j]),mul_le_mul_of_nonneg_left he hd]
  have hg := (sum_bound (f := fun v => x (gate j v)) (h.events j)).trans
    (mul_le_mul_of_nonneg_left (grow (b := S.H+2) hd hu) (count_ge _))
  have ht := (abs_sq (h.selectors j)).trans (grow hd hu)
  unfold charge
  linarith [mul_le_mul_of_nonneg_left ht D.b_pos.le,
    mul_le_mul_of_nonneg_left hs D.a_pos.le]

theorem good_payload (hd : 0 ≤ δ) (hu : δ ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Good x δ s) :
    (∑ i, x (store i)^2) + (D.z:ℝ) * x score ^ 2 ≤
      9*count S.Y + 64*D.z + count S.Y *17*δ - s := by
  obtain ⟨a,h₁,h₂,hy,hz⟩ := h.blend
  have hh : (3 + 5*a + δ)^2 ≤ 9 + 55*a + 17*δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) hd]
  have ht : x score ^ 2 ≤ 64 - 14*(a+s) := by
    apply (abs_sq hz).trans
    nlinarith [show 0 ≤ (a+s)*(2-(a+s)) from mul_nonneg (by linarith) (by linarith)]
  have he := (sum_bound (f := fun i => x (store i)) hy).trans
    (mul_le_mul_of_nonneg_left hh (count_ge _))
  linarith [mul_le_mul_of_nonneg_left ht D.z_pos.le,
    mul_le_mul_of_nonneg_right D.hz h₁,mul_le_mul_of_nonneg_right D.z_ge hs,
    mul_nonneg (count_ge S.Y) h₁]
def margin (W : ℚ) := 1 / (D.loss W + 2)

theorem margin_pos {W} (hW : D.Big W) : 0 < D.margin W :=
  div_pos one_pos (by linarith [D.loss_nonneg hW])

theorem margin_le {W} (hW : D.Big W) : D.margin W ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [D.loss_nonneg hW])

theorem round_good {W} (hW : D.Big W) (hd : 0 ≤ δ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hδ : δ ≤ D.margin W * s) (h : Good x δ s) : D.round W x := by
  have hu : δ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right (D.margin_le hW) hs]
  have hl : D.loss W * δ ≤ s := by
    rw [margin,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by linarith [D.loss_nonneg hW])] at hδ
    linarith
  have hf := (sum_bound (f := fun i => x (fresh i)) h.inputs).trans
    (mul_le_mul_of_nonneg_left (grow (b := 2) hd hu) (count_ge _))
  have hm := (sum_bound (f := fun i => x (mem i)) h.memory).trans
    (mul_le_mul_of_nonneg_left (grow (b := S.H+2) hd hu) (count_ge _))
  have hg := all_bound (D.good_events hd hu h)
  have hy := D.good_payload hd hu hs hs' h
  rw [round_iff]
  unfold energy mass
  unfold loss at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hf (zero_le_one.trans hW.1),hm,hg,hy]

def ellipsoid {W : ℚ} (hW : D.Big W) : Body S where
  ok := D.round W
  compact := D.round_compact hW
  formula := fun _ _ => D.round_test _
  start := D.round_start hW
  small := fun _ => D.round_small hW
  margin := D.margin W
  pos := D.margin_pos hW
  le := D.margin_le hW
  allow := fun _ _ _ => D.round_good hW
  reject := D.round_reject W
  excess := D.round_excess W

end Scale

end Geometry

end Attainable
end
