module

public import RateReview.Proofs.Geometry.Shapes

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry


/-- Polynomial clipping which preserves the two input endpoints exactly.
For |x| ≤ R, the factor in parentheses is strictly positive. -/
def denom (R : ℕ) := 2 * (R^2 + 1 : ℝ)
def factor (R : ℕ) (x : ℝ) := 1 + (1 - x^2) / denom R
def clamp (R : ℕ) (x : ℝ) := x * factor R x ^ (R^2+1)

theorem denom_pos (R : ℕ) : 0 < denom R := by unfold denom; positivity

variable {R : ℕ} {x : ℝ}

/-- A reciprocal form of Bernoulli's inequality. -/
theorem basic {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (1 + n*(1-a)) * a^n ≤ 1 := by
  have he : 1-a ≤ a⁻¹-1 := by
    apply le_sub_iff_add_le.mpr
    rw [← one_div,le_div_iff₀ ha]
    nlinarith [sq_nonneg (1-a)]
  have hh := one_add_mul_le_pow (a := a⁻¹ - 1)
    (by linarith [inv_pos.mpr ha]) n
  rw [add_sub_cancel,inv_pow] at hh
  rw [← one_div (a^n),le_div_iff₀ (pow_pos ha n)] at hh
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_right _ (pow_pos ha n).le
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) _

theorem factor_pos (hx : |x| ≤ R) : 0 < factor R x := by
  unfold factor
  have : -1 < (1-x^2) / denom R := by
    rw [lt_div_iff₀ (denom_pos R)]
    unfold denom
    linarith [Scale.abs_sq hx,sq_nonneg (R:ℝ)]
  linarith

theorem clamp_abs (hx : |x| ≤ R) : |clamp R x| ≤ 1 := by
  have he := basic (factor_pos hx) (2*(R^2+1))
  have hp : 1 + ((2*(R^2+1) : ℕ) : ℝ)*(1-factor R x) = x^2 := by
    push_cast
    change 1 + denom R * (1 - (1 + (1-x^2)/denom R)) = _
    unfold denom
    field_simp
    ring
  rw [hp,mul_comm 2,pow_mul,← mul_pow] at he
  unfold clamp
  nlinarith [sq_abs (x * factor R x ^ (R^2+1))]

theorem factor_le (hx : |x| ≤ R) : factor R x ^ (R^2+1) ≤ 2 := by
  have he := basic (factor_pos hx) (R^2+1)
  have hp : 1 + ((R^2+1 : ℕ) : ℝ)*(1-factor R x) = (1+x^2)/2 := by
    push_cast
    unfold factor denom
    field_simp
    ring
  rw [hp] at he
  nlinarith [mul_nonneg (sq_nonneg x) (pow_pos (factor_pos hx) (R^2+1)).le]

def pin (s : Bool) : ℝ := if s then 1 else -1
def weigh (R : ℕ) (x : ℝ) (s : Bool) := (1 + pin s * clamp R x) / 2

@[simp] theorem pin_abs (b : Bool) : |pin b| = 1 := by cases b <;> norm_num [pin]

theorem weigh_range (hx : |x| ≤ R) (s : Bool) : weigh R x s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (clamp_abs hx)
  cases s <;> norm_num [weigh,pin] <;> constructor <;> linarith

theorem weigh_exact (R : ℕ) (a s : Bool) :
    weigh R (pin a) s = if a = s then 1 else 0 := by
  cases a <;> cases s <;> norm_num [weigh,pin,clamp,factor]

def ReadsBit (x : ℝ) (s : Bool) := if s then -1/4 ≤ x else x < 1/4

theorem pin_reads (s : Bool) : ReadsBit (pin s) s := by cases s <;> norm_num [ReadsBit,pin]

theorem weigh_wrong (hx : |x| ≤ R) {a s : Bool} (ha : ReadsBit x a) (hne : a ≠ s) :
    weigh R x s ≤ 3/4 := by
  have hf := factor_le hx
  have hp := pow_pos (factor_pos hx) (R^2+1)
  cases a <;> cases s <;> try contradiction
  all_goals norm_num [ReadsBit,weigh,pin,clamp] at ha ⊢
  all_goals nlinarith

end Signal

end Attainable
end
