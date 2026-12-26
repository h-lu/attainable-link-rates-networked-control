module

public import RateReview.Proofs.Fan.Prices

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch


structure Clock where
  width : ℕ
  extra : ℕ
  boot : ℕ
  positive : 0 < width
  initial : 0 < boot

def Clock.span (C : Clock) := C.extra + C.width

theorem Clock.pos (C : Clock) : 0 < C.span := Nat.add_pos_right _ C.positive

inductive Tick (C : Clock) (A : Type)
  | wait (j : Fin C.boot)
  | row (j : Fin C.span) (now : A) (prev : Option A)
  deriving Fintype

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}


namespace Tick

def start : Tick C A := .wait ⟨0,C.initial⟩

def close : Tick C A → Prop
  | .wait _ => False
  | .row l _ _ => l.val+1 = C.span

def prev : Tick C A → Option A
  | .wait _ => none
  | .row _ _ y => y

def fires : Tick C A → Prop
  | .wait _ => False
  | .row j _ _ => j.val=0

def bill : Tick C A → Option A
  | .wait _ => none
  | .row j _ x => if j.val < C.extra then none else x

end Tick

/-- A reset is always allowed. The first frame pays for a reset and each
subsequent frame pays for the preceding, already tested command. -/
def Follows : Tick C A → Tick C A → Prop
  | .wait j,.wait i => i.val = 0 ∨ i.val = j.val+1
  | .row ..,.wait i => i.val = 0
  | .wait j,.row i _ y => j.val+1 = C.boot ∧ i.val = 0 ∧ y = none
  | .row j a x,.row i b y =>
      (j.val+1 = C.span ∧ i.val = 0 ∧ y = some a) ∨
      (i.val = j.val+1 ∧ b = a ∧ y = x)

structure Valid (z : ℕ → Tick C A) : Prop where
  first : z 0 = Tick.start
  step : ∀ t, Follows (z t) (z (t+1))

def count (z : ℕ → Tick C A) : ℕ → ℕ
  | 0 => 0
  | i+1 => count z i + if (z i).close then 1 else 0

def Live (z : ℕ → Tick C A) := ∀ k, ∃ t, k ≤ count z t

def Emits (z : ℕ → Tick C A) (u : ℕ → Option A) :=
  ∀ t, (z t).close → u (count z t) = (z t).prev

theorem count_le (z : ℕ → Tick C A) (t) : count z t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [count]; split <;> omega

theorem mono (z : ℕ → Tick C A) : Monotone (count z) :=
  monotone_nat_of_le_succ fun t => by rw [count]; exact Nat.le_add_right ..

theorem at_count (hz : Live z) (k : ℕ) :
    ∃ t, (z t).close ∧ count z t = k := by
  obtain ⟨t,ht⟩ := hz (k+1)
  induction t with
  | zero => rw [count] at ht; omega
  | succ t ih =>
    rw [count] at ht
    split at ht
    · next h =>
      rcases eq_or_ne (count z t) k with he|he
      · exact ⟨t,h,he⟩
      apply ih; omega
    apply ih; omega

theorem count_strict (h : (z t).close) (hl : t < j) : count z t < count z j :=
  lt_of_lt_of_le (by rw [count,ite_eq_left h]; omega : count z t < count z (t+1))
    (mono z hl)

theorem index_unique (h : (z t).close) (h' : (z j).close)
    (he : count z t = count z j) : t = j := by
  rcases lt_trichotomy t j with hh|hh|hh
  · exact ((count_strict h hh).ne he).elim
  · exact hh
  exact ((count_strict h' hh).ne he.symm).elim

theorem emits_of (h : Live z) : ∃ u, Emits z u := by
  choose f hf hf' using at_count h
  refine ⟨fun k => (z (f k)).prev,fun t ht => ?_⟩
  dsimp only
  rw [index_unique (hf _) ht (hf' _)]

end Frame

end Attainable
end
