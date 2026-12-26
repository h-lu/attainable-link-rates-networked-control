module

public import RateReview.Proofs.Geometry.Form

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

variable (D : Scale S)

/-- This shift cancels the linear terms arising from the selectors.
The coordinates at a gate are used in precisely one sum. -/
def c := 4 * (Fintype.card S.V + 1 : ℚ) * D.a / (3 * Fintype.card S.V + 4 : ℚ)

def d (S : Layout) := -(2 * Fintype.card S.V : ℚ) / (3 * Fintype.card S.V + 4 : ℚ)

def center : Codes S
  | gate _ _ => -D.c
  | aux _ => -d S
  | _ => 0

theorem center_eq :
    2 * (D.c:ℝ) + (D.a:ℝ) * (d S:ℝ) = 2 * D.a ∧
    2 * (D.b:ℝ) * (d S:ℝ) + count S.V * (D.a:ℝ) * (D.c:ℝ) = 0 := by
  unfold c d b count
  push_cast
  constructor <;> field_simp <;> ring

def shift (x : Space S) := x - real D.center

def charge (x : Space S) (j : S.J) :=
  (D.b:ℝ) * x (aux j)^2 + (∑ v, x (gate j v)^2) +
    (D.a : ℝ) * (2 + x (aux j)) * sumGate x j

def energy (W : ℚ) (x : Space S) :=
  (W:ℝ) * (∑ i, x (fresh i)^2) +
  ((∑ i, x (mem i)^2) + (∑ j, D.charge x j) +
    (∑ i, x (store i)^2) + (D.z:ℝ) * x score ^ 2)

theorem shifted_term (x : Space S) (j : S.J) :
    D.quadTerm (D.shift x) j = D.charge x j + D.quadTerm (D.shift 0) j := by
  let X := fun v => x (gate j v)
  let T := x (aux j)
  have hv (v) :
      (X v + D.c)^2 + (D.a:ℝ)*(T+d S)*(X v+D.c) =
      (X v)^2 + (D.a:ℝ)*(2+T)*X v + (D.a:ℝ)*D.c*T +
        ((D.c:ℝ)^2 + (D.a:ℝ)*(d S:ℝ)*D.c) := by
    linear_combination X v * D.center_eq.1
  have hs := congrArg (fun f : S.V → ℝ => ∑ v, f v) (funext hv)
  conv_rhs at hs => simp only [Finset.sum_add_distrib]
  simp only [quadTerm,charge,shift,center,real,Pi.sub_apply,Pi.zero_apply,
    Rat.cast_neg,sub_neg_eq_add,zero_add,sumGate]
  dsimp only [X,T] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs ⊢
  have he := D.center_eq.2
  unfold count at he
  linear_combination hs + x (aux j) * he

theorem shifted (W : ℚ) (x : Space S) :
    D.quad W (D.shift x) = D.energy W x + D.fixed (D.shift 0) := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => D.shifted_term x j
  unfold quad energy fixed
  rw [hs,Finset.sum_add_distrib]
  simp only [shift,center,real,Pi.sub_apply,Pi.zero_apply,
    Rat.cast_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    Finset.sum_const_zero,mul_zero,add_zero,zero_add]
  ring

def correction : ℚ := ∑ _ : S.J, (D.b * d S ^ 2 + Fintype.card S.V *
  (D.c ^ 2 + D.a * d S * D.c))

theorem correction_eq : (D.correction:ℝ) = D.fixed (D.shift 0) := by
  simp [correction,fixed,quadTerm,shift,center,real]
  ring

def cost : ℚ :=
  (Fintype.card S.M + Fintype.card S.J * (Fintype.card S.V:ℚ)) * (S.H+2 : ℚ)^2 +
    9 * Fintype.card S.Y + 64 * D.z

theorem cost_eq : (D.cost:ℝ) = mass S D.z := by simp [cost,mass,count]

def threshold (W : ℚ) : ℚ :=
  4 * (W * Fintype.card S.F + D.b * Fintype.card S.J) + D.cost + D.correction

theorem threshold_eq (W : ℚ) : (D.threshold W:ℝ) =
    4 * ((W:ℝ) * count S.F + D.b * count S.J) + mass S D.z + D.fixed (D.shift 0) := by
  simp [threshold,cost_eq,correction_eq,count]

def Big (W : ℚ) :=
  1 ≤ (W:ℝ) ∧ 4 * (D.b:ℝ) * count S.J + mass S D.z + D.fixed (D.shift 0) < W

theorem big_exists : ∃ W, D.Big W := by
  obtain ⟨w,hw⟩ := exists_nat_gt
    (max 1 (4 * (D.b:ℝ) * count S.J + mass S D.z + D.fixed (D.shift 0)))
  refine ⟨w,?_⟩
  unfold Big
  push_cast
  exact ⟨(le_max_left _ _).trans hw.le,
    (le_max_right _ _).trans_lt hw⟩

theorem threshold_pos {W} (hW : D.Big W) : 0 < D.threshold W := by
  apply Rat.cast_pos (K := ℝ) |>.mp
  rw [D.threshold_eq]
  have hw : 0 ≤ (W : ℝ) := zero_le_one.trans hW.1
  have h : 0 < mass S D.z := by
    have h := D.z_pos
    unfold mass count
    positivity
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg hw (count_ge _)) (mul_nonneg D.b_pos.le (count_ge _)))) h)
    (D.fixed_nonneg _)

def round (W : ℚ) (x : Space S) :=
  D.quad W (D.shift x) ≤ D.threshold W

theorem round_iff (W) (x : Space S) :
    D.round W x ↔ D.energy W x ≤
      4 * ((W:ℝ) * count S.F + D.b * count S.J) + mass S D.z := by
  rw [round,shifted,threshold_eq,add_le_add_iff_right]

theorem round_small {W} (hW : D.Big W) {x : Space S} (hx : D.round W x) (i : S.F) :
    |x (fresh i)| ≤ radius S := by
  have he := (D.weighted_input hW.1 (D.shift x) i).trans hx
  simp only [shift,center,real,Pi.sub_apply,Rat.cast_zero,sub_zero] at he
  rw [threshold_eq] at he
  have h : (W:ℝ) * x (fresh i)^2 ≤ W * (4*count S.F + 1) := by linarith [hW.2]
  have hb := le_of_mul_le_mul_left h (zero_lt_one.trans_le hW.1)
  rw [radius]
  unfold count at hb
  push_cast
  nlinarith [sq_abs (x (fresh i)),Nat.cast_nonneg (α := ℝ) (Fintype.card S.F)]

end Scale

end Geometry

end Attainable
end
