module

public import RateReview.Proofs.Frame.Stream

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}

variable {c : Option A → ℝ} {v r δ : ℝ} {q : Tick C A}

structure UnitCost (c : Option A → ℝ) : Prop where
  full : c none = 1
  bounds : ∀ a, 0 ≤ c a ∧ c a ≤ 1


def paid (C : Clock) (x : ℝ) := (C.extra+C.width*x) / C.span

theorem paid_eq (C : Clock) (x : ℝ) : C.span * paid C x = C.extra+C.width*x := by
  rw [paid,mul_div_cancel₀ _ (Nat.cast_pos.mpr C.pos : (0:ℝ)<C.span).ne']

theorem paid_mono (C : Clock) : Monotone (paid C) := by
  intro a b h
  unfold paid
  gcongr

theorem paid_one (C : Clock) : paid C 1 = 1 := by
  rw [paid,mul_one,← Nat.cast_add]
  exact div_self (Nat.cast_pos.mpr C.pos : (0:ℝ)<C.span).ne'

theorem paid_lt (C : Clock) (h : r < 1) : paid C r < 1 := by
  rw [paid,div_lt_iff₀ (Nat.cast_pos.mpr C.pos : (0:ℝ)<C.span),one_mul,Clock.span,
    Nat.cast_add]
  exact add_lt_add_right (mul_lt_of_lt_one_right (Nat.cast_pos.mpr C.positive) h) _

theorem paid_add (C : Clock) (x y : ℝ) : paid C (x+y) = paid C x + C.width*y/C.span := by
  simp only [paid,← add_div,mul_add,add_assoc]

def subtotal (C : Clock) (p v : ℝ) (i : ℕ) :=
  (min i C.extra : ℕ) + ↑(i-C.extra : ℕ)*p - i*v

theorem subtotal_zero (C : Clock) (p v) : subtotal C p v 0 = 0 := by simp [subtotal]

theorem subtotal_step (hc : UnitCost c) (C : Clock) (x v i) :
    subtotal C (c x) v (i+1) =
      subtotal C (c x) v i + c (if i<C.extra then none else x) - v := by
  unfold subtotal
  split
  · next h =>
    rw [hc.full,min_eq_left h,min_eq_left h.le,Nat.sub_eq_zero_of_le h,
      Nat.sub_eq_zero_of_le h.le]
    push_cast; ring
  next h =>
    have hh := le_of_not_gt h
    rw [min_eq_right (by omega),min_eq_right hh,
      show i+1-C.extra=i-C.extra+1 by omega]
    push_cast; ring

theorem subtotal_full (C : Clock) (p r) :
    subtotal C p (paid C r) C.span = C.width*(p-r) := by
  rw [subtotal,paid_eq,min_eq_right (show C.extra ≤ C.span from Nat.le_add_right ..),
    Clock.span,Nat.add_sub_cancel_left]
  ring

theorem subtotal_bounds (C : Clock) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hi : i ≤ C.span) :
    -(C.span:ℝ) ≤ subtotal C p v i ∧ subtotal C p v i ≤ C.span := by
  have hm : ((min i C.extra : ℕ) : ℝ) + ↑(i-C.extra : ℕ) = i := by
    exact_mod_cast (show min i C.extra + (i-C.extra) = i by omega)
  have hl : (i:ℝ) ≤ C.span := by exact_mod_cast hi
  unfold subtotal
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i-C.extra)) hp.1,
      Nat.cast_nonneg (α := ℝ) (min i C.extra),mul_le_of_le_one_right
        (Nat.cast_nonneg (α := ℝ) i) hv.2]
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (i-C.extra)) hp.2,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hv.1]

end Frame

end Attainable
end
