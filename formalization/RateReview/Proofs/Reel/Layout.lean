module

public import RateReview.Proofs.Reel.Word

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

variable [Fintype Y]

def tape (Y : Type) [Fintype Y] : Screen (Word Y) where
  X := Option (Mark Y)
  init := []
  blank := none
  render w i := w[i]?
  start _ _ := rfl

theorem reads (a : Option (Mark Y)) : (tape Y).Tests (fun w => w.head? = a) := by
  refine ⟨fun x => x.first = true → x.here = a,by simp [solid],?_⟩
  intro w
  simp only [List.head?_eq_getElem?]
  constructor
  · intro h i hi
    cases i with
    | zero => exact h
    | succ i => contradiction
  · exact fun h => h 0 rfl

theorem push (a : Mark Y) (P) : (tape Y).Writes P (List.cons a) := by
  refine ⟨fun x => if x.first then some a else x.left,rfl,?_⟩
  intro w _ i
  cases i <;> rfl

def out (a : Option (Mark Y)) (x : View (Option (Mark Y))) :=
  if x.right = none ∧ x.here ≠ none ∧ a.map Prod.fst = some true then a else x.right

omit [Fintype Y] in
theorem out_eq (w : Word Y) (i : ℕ) :
    out w.head? (window none (fun k => w[k]?) i) = (turn w)[i]? := by
  rcases w with _|⟨⟨_|_,y⟩,l⟩
  · simp [out,window,turn]
  · simp [out,window,turn]
  simp only [out,window,turn,ite_true,List.head?_cons,Option.map_some,
    List.getElem?_cons_succ]
  rcases lt_trichotomy i l.length with hi | he | hi
  · rw [List.getElem?_append_left hi,ite_eq_right (by simp [hi])]
  · subst i
    rw [List.getElem?_append_right le_rfl]
    simp
  · rw [List.getElem?_eq_none (by simp; omega : ((true,y)::l).length ≤ i),
      List.getElem?_eq_none hi.le,List.getElem?_eq_none (by simp; omega)]
    simp

theorem rotate (a : Option (Mark Y)) : (tape Y).Writes (fun w => w.head? = a) turn := by
  refine ⟨out a,by simp [out,solid,tape],?_⟩
  intro w h i
  subst a
  exact out_eq _ _

abbrev State (Y : Type) := Word Y × Word Y
abbrev board (Y : Type) [Fintype Y] := (tape Y).prod (tape Y)

inductive Edit (Y : Type)
  | idle
  | write (a : Mark Y)
  | install
  deriving Fintype

def shift (e : Edit Y) (w : State Y) : State Y :=
  match e with
  | .idle => (turn w.1,w.2)
  | .write a => (turn w.1,a::w.2)
  | .install => (w.2,[])

theorem shifts (a : Option (Mark Y)) (e : Edit Y) :
    (board Y).Writes (fun w => w.1.head? = a) (shift e) := by
  cases e with
  | idle => exact ((rotate a).prod (Screen.Writes.identity (tape Y) (fun _ => True))).imp (fun _ h => ⟨h,trivial⟩)
  | write y => exact ((rotate a).prod (push y (fun _ => True))).imp (fun _ h => ⟨h,trivial⟩)
  | install => exact ⟨fun x => (x.here.2,none),rfl,fun _ _ _ => rfl⟩

end Reel

end Attainable
end
