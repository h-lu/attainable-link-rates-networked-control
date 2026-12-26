module

public import RateReview.Proofs.Relay.Index

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

/-- A true flag retains the letter on the next lap. -/
abbrev Mark (Y : Type) := Bool × Y
abbrev Word (Y : Type) := List (Mark Y)

def turn : Word Y → Word Y
  | [] => []
  | (b,y)::l => if b then l ++ [(b,y)] else l

def front (l : Word Y) (t : ℕ) := ((turn^[t] l).head?).map Prod.snd

def cycle (l : List Y) : Word Y := l.map (fun y => (true,y))
def once (l : List Y) : Word Y := l.map (fun y => (false,y))

theorem turn_once (y : Y) (l : List Y) (w : Word Y) :
    turn (once (y::l) ++ w) = once l ++ w := rfl

theorem first (l : List Y) (w : Word Y) {i : ℕ} (hi : i < l.length) :
    front (once l ++ w) i = some l[i] := by
  induction l generalizing i with
  | nil => contradiction
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [front,Function.iterate_succ_apply,turn_once]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem exhausted (l : List Y) (w : Word Y) :
    turn^[l.length] (once l ++ w) = w := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons,Function.iterate_succ_apply,turn_once,ih]

theorem rotating (l : List Y) : turn (cycle l) = cycle (l.rotate 1) := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [List.rotate_cons_succ,List.rotate_zero]
    simp [cycle,turn]

theorem rounds (l : List Y) (i : ℕ) : turn^[i] (cycle l) = cycle (l.rotate i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',ih,rotating,List.rotate_rotate]

theorem lap (l : List Y) (i) : front (cycle l) i = l[i % l.length]? := by
  cases l with
  | nil => rw [front,rounds]; simp [cycle]
  | cons a l =>
    rw [front,rounds,cycle,List.head?_map,List.head?_eq_getElem?,
      List.getElem?_rotate (by simp),zero_add,Option.map_map]
    simp

theorem past (l : List Y) (w : Word Y) (i) :
    front (once l ++ w) (l.length+i) = front w i := by
  rw [front,add_comm,Function.iterate_add_apply,exhausted]; rfl

end Reel

end Attainable
end
