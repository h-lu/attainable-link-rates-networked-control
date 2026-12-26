module

public import RateReview.Proofs.Frame.Upper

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

open Rhythm

variable {d : ℕ} {β : ℚ} {x' : Vec d} {B : Amount} {X : Kind} {i' : Fin d}
  {o : A → Rhythm.Output d}


def bill (o : A → Rhythm.Output d) (z : ℕ → Tick C A) : Tape d :=
  fun t => (z t).bill.bind o

def tape (o : A → Rhythm.Output d) (u : ℕ → Option A) : Tape d :=
  fun t => (u t).bind o

def price (o : A → Rhythm.Output d) (i : Fin d) (x : Option A) :=
  Rhythm.cost i (x.bind o)

theorem unit (o : A → Rhythm.Output d) (i) : UnitCost (price o i) :=
  ⟨rfl,fun _ => cost_unit _ _⟩

def scaled (C : Clock) (x : Vec d) : Vec d := fun i => paid C (x i)

theorem plain (h : C.extra=0) (x : Vec d) : scaled C x = x := by
  funext i
  have hp : (0:ℝ)<C.width := Nat.cast_pos.mpr C.positive
  simp only [scaled,paid,Clock.span,h,zero_add,Nat.cast_zero]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem double (h : C.extra=C.width) (x : Vec d) : scaled C x = phi x := by
  funext i
  have hp : (0:ℝ)<C.width := Nat.cast_pos.mpr C.positive
  simp only [scaled,paid,Clock.span,h,Nat.cast_add,phi]
  field_simp
  ring

structure Space (C : Clock) (β : ℚ) where
  half : C.extra ≤ C.width
  k : ℕ
  small : (β:ℝ)+tolerance k ≤ 1
  prepaid : Funded C (β+tolerance k)

theorem provision (hβ : β < 1) (w e : ℕ) (hw : 0 < w) (he : e ≤ w) :
    ∃ C : Clock, C.width=w ∧ C.extra=e ∧ Nonempty (Space C β) := by
  obtain ⟨k,hk⟩ := Ledger.tolerance_small (show 0 < 1-(β:ℝ) from sub_pos.mpr (by exact_mod_cast hβ))
  have hs : (β:ℝ)+tolerance k < 1 := by linarith [tolerance_pos k]
  let C : Clock := ⟨w,e,1,hw,Nat.one_pos⟩
  have hp := sub_pos.mpr (paid_lt C hs)
  obtain ⟨n,hn⟩ := exists_nat_gt ((C.span:ℝ)/(1-paid C (β+tolerance k)))
  have hh := (div_lt_iff₀ hp).mp hn
  refine ⟨⟨w,e,n+1,hw,Nat.succ_pos n⟩,rfl,rfl,⟨he,k,hs.le,?_⟩⟩
  change (C.span:ℝ) ≤ ((n+1:ℕ):ℝ)*(1-paid C (β+tolerance k))
  push_cast; linarith

def bonus (C : Clock) (B : Amount) (k) := ceiling C + C.width * B k + C.boot

theorem physical (C : Clock) (hx : 0 ≤ x') (h : Cap (tape o (launch f)) x' B) :
    Cap (bill o (stream C f)) (scaled C x') (bonus C B) := by
  intro k i t n
  have hu := upper (unit o i) f C (add_nonneg (hx i) (tolerance_pos k).le) (h k i) t n
  apply hu.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [paid_add,scaled]
  apply add_le_add_right
  rw [div_le_iff₀ (Nat.cast_pos.mpr C.pos : (0:ℝ)<C.span),mul_comm (tolerance k)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left ..)) (tolerance_pos _).le

theorem high (C : Clock) (hx : 0 ≤ x') (h : Achieves X (tape o (launch f)) x') :
    Achieves X (bill o (stream C f)) (scaled C x') := by
  obtain ⟨B,h,hc⟩ := h
  refine ⟨_,physical C hx h,fun he => ?_⟩
  have hh := hc he
  exact PR.nadd.to_comp.comp ((PR.nadd.to_comp.comp ((Computable.const _).pair
    (PR.nmul.to_comp.comp ((Computable.const _).pair hh)))).pair (.const _))

end Frame

end Attainable
end
