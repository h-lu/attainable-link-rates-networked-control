module

public import RateReview.Proofs.Frame.Price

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


def credit (c : Option A → ℝ) (r : ℝ) : Tick C A → ℝ
  | .wait i => i.val*(1-paid C r)
  | .row j _ x => C.span + subtotal C (c x) (paid C r) j.val

def due (c : Option A → ℝ) (r : ℝ) (q : Tick C A) :=
  if q.close then C.width*(c q.prev-r) else 0

def Funded (C : Clock) (r : ℝ) := (C.span : ℝ) ≤ C.boot * (1-paid C r)

theorem Funded.mono (hf : Funded C r) (h : v ≤ r) : Funded C v :=
  hf.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (paid_mono C h) _) (Nat.cast_nonneg _))

theorem paid_unit (C : Clock) (hr : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ paid C r ∧ paid C r ≤ 1 :=
  ⟨by have := hr.1; unfold paid; positivity,(paid_mono C hr.2).trans_eq (paid_one C)⟩

def ceiling (C : Clock) := C.boot + 2*C.span

theorem limits (hc : UnitCost c) (hr : 0 ≤ r ∧ r ≤ 1) (q : Tick C A) :
    0 ≤ credit c r q ∧ credit c r q ≤ ceiling C := by
  have hv := paid_unit C hr
  have hb := Nat.cast_nonneg (α := ℝ) C.boot
  have hs := Nat.cast_nonneg (α := ℝ) C.span
  cases q with
  | wait l =>
    have hh : (l.val:ℝ) ≤ C.boot := Nat.cast_le.mpr l.isLt.le
    rw [credit,ceiling]; push_cast
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv.2),by
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) l.val)
        (by linarith : 1-paid C r ≤ 1)]⟩
  | row l a x =>
    have hh := subtotal_bounds C (hc.bounds x) hv l.isLt.le
    rw [credit,ceiling]; push_cast
    constructor <;> linarith

theorem row_due (hc : UnitCost c) (l : Fin C.span) (a x r) :
    credit c r (.row l a x) + c (Tick.bill (.row l a x)) - paid C r - due c r (.row l a x) =
      C.span + subtotal C (c x) (paid C r) (if l.val+1=C.span then 0 else l.val+1) := by
  rw [credit,due,Tick.bill,Tick.close,Tick.prev]
  have he := subtotal_step hc C x (paid C r) l.val
  by_cases hh : l.val+1=C.span
  · rw [ite_eq_left hh,ite_eq_left hh]
    rw [hh,subtotal_full] at he
    rw [subtotal_zero]
    linarith
  rw [ite_eq_right hh,ite_eq_right hh]
  linarith

theorem step_le (hc : UnitCost c) (hr : 0 ≤ r ∧ r ≤ 1) (hf : Funded C r)
    {q' : Tick C A} (h : Follows q q') :
    credit c r q' ≤ credit c r q + c q.bill - paid C r - due c r q := by
  cases q with
  | wait i =>
    rw [credit,Tick.bill,hc.full,due,Tick.close,ite_eq_right (not_false)]
    cases q' with
    | wait j =>
      rw [Follows] at h
      rw [credit]
      have hh : (j.val:ℝ) ≤ i.val + 1 := by exact_mod_cast (show j.val ≤ i.val+1 by omega)
      linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (paid_unit C hr).2)]
    | row j b y =>
      rw [Follows] at h
      rw [credit,h.2.1,subtotal_zero]
      unfold Funded at hf
      rw [← h.1,Nat.cast_add,Nat.cast_one] at hf
      linarith
  | row i a x =>
    rw [row_due hc]
    cases q' with
    | wait j =>
      rw [Follows] at h
      rw [credit,h,Nat.cast_zero,zero_mul]
      have hh := subtotal_bounds C (hc.bounds x) (paid_unit C hr)
        (show (if i.val+1=C.span then 0 else i.val+1) ≤ C.span by split <;> omega)
      linarith
    | row j b y =>
      rw [Follows] at h
      rw [credit]
      rcases h with h|h
      · rw [ite_eq_left h.1,h.2.1,subtotal_zero,subtotal_zero]
      rw [ite_eq_right (by omega : i.val+1 ≠ C.span),h.1,h.2.2]

end Frame

end Attainable
end
