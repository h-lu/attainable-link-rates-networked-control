module

public import RateReview.Proofs.Dial.Select

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


namespace Prices
variable {P : ℕ} (R : Prices P)

def budget (j : ℕ) (b : Bool) := if b then (R.T:ℝ) - rat (R.q j).1 else (rat (R.q j).1:ℝ)
def quota (j : ℕ) (b : Bool) := if b then (R.q j).2.2 else (R.q j).2.1

theorem facts (j) :
    top P - 3*width P j < level P (R.quota j false) ∧
      level P (R.quota j false) < R.budget j false ∧
      R.T - top P + 2*width P j < level P (R.quota j true) ∧
      level P (R.quota j true) < R.budget j true := by
  obtain ⟨ha,hb,hc,hd⟩ := R.works j
  exact ⟨by simp only [quota,ite_false,Bool.false_eq_true]; linarith,hb,
    by simp only [quota,ite_true]; linarith,hd⟩

theorem split (j) : R.budget j false + R.budget j true = R.T := by simp [budget]

theorem near {i j : ℕ} (hP : 2 ≤ P) (h : i < j) : width P j ≤ width P i / 2 := by
  have he := Slow.tol_down (show i+6+1 ≤ j+6 by omega)
  rw [Slow.tol_half (i+6)] at he
  unfold width
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right he (separation hP).le

theorem small (hP : 2 ≤ P) (j) : width P j ≤ gap P / 64 := by
  have he := Slow.tol_down (show 6 ≤ j+6 by omega)
  rw [show tolerance 6 = 1/64 by norm_num [tolerance]] at he
  unfold width
  linarith [mul_le_mul_of_nonneg_right he (separation hP).le]

theorem pos : 0 < R.T := by
  apply Rat.cast_pos (K := ℝ) |>.mp
  linarith [separation R.high,nonneg R.high,gap_eq P,R.low]

theorem below (j b) : level P (R.quota j b) < R.budget j b := by
  cases b
  · exact (R.facts j).2.1
  · exact (R.facts j).2.2.2

theorem inside (j b) :
    bottom P < level P (R.quota j b) ∧ R.budget j b < top P := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R.facts j
  have := R.split j
  have hg := gap_eq P
  have he := separation R.high
  have hl := R.low
  have hu := R.upper
  have hw := small R.high j
  have hw' := width_pos R.high j
  cases b <;> constructor <;> linarith

theorem nonnegative (j b) : 0 ≤ R.budget j b :=
  (nonneg R.high).trans ((R.inside j b).1.trans (R.below j b)).le

theorem proper (j b) : 0 < rat (R.quota j b) ∧ rat (R.quota j b) < 1 := by
  have h₁ := (R.inside j b).1
  have h₂ := (R.below j b).trans (R.inside j b).2
  unfold level at h₁ h₂
  have hp := separation R.high
  constructor
  · apply Rat.cast_pos (K := ℝ) |>.mp
    exact pos_of_mul_pos_left (b := gap P) (by linarith) hp.le
  · rw [← Rat.cast_lt (K := ℝ),Rat.cast_one]
    exact lt_of_mul_lt_mul_right (by linarith [gap_eq P]) hp.le

theorem pin {j i : ℕ} (h : ∀ b, level P (R.quota j b) ≤ R.budget i b) : j = i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R.facts j
  obtain ⟨g₁,g₂,g₃,g₄⟩ := R.facts i
  rcases lt_trichotomy j i with h' | hh | h'
  · linarith [near R.high h',width_pos R.high j,R.split i,h true]
  · exact hh
  · linarith [near R.high h',width_pos R.high i,R.split i,h false]

theorem allowance (j : ℕ) :
    (2*(j:ℝ)) * (top P - R.budget j false) ≤ gap P := by
  have he : (j:ℝ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hf : (2*(j:ℝ)) * (3*tolerance (j+6)) ≤ 1 := by
    unfold tolerance
    rw [pow_add]
    field_simp
    linarith
  have hx : top P - R.budget j false ≤ 3*width P j :=
    by linarith [(R.facts j).1,(R.facts j).2.1]
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*(j:ℝ))).trans
  unfold width
  linarith [mul_le_mul_of_nonneg_right hf (separation R.high).le]

end Prices

end Dial

end Attainable
end
