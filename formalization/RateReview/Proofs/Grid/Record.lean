module

public import RateReview.Proofs.Grid.Regular

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


namespace Law
variable {S A : Type} {E : Screen S} (D : Law S A E) {u : ℕ → A} {t : ℕ}


def state (u : ℕ → A) : ℕ → S
  | 0 => E.init
  | i+1 => D.apply (u i) (state u i)

def Through (u : ℕ → A) (t : ℕ) := ∀ i < t, D.valid (u i) (D.state u i)
def Plays (u : ℕ → A) := ∀ i, D.valid (u i) (D.state u i)

def accept (a : A) : View E.X → Prop := Classical.choose (D.tests a)
def step (a : A) : View E.X → E.X := Classical.choose (D.writes a)

theorem accept_blank (a : A) : D.accept a (solid E.blank) :=
  (Classical.choose_spec (D.tests a)).1

theorem accept_iff (a : A) (s) : D.valid a s ↔ ∀ i, D.accept a (E.view s i) :=
  (Classical.choose_spec (D.tests a)).2 s

theorem advance_blank (a : A) : D.step a (solid E.blank) = E.blank :=
  (Classical.choose_spec (D.writes a)).1

theorem advance {a s} (h : D.valid a s) (i : ℕ) :
    D.step a (E.view s i) = E.render (D.apply a s) i :=
  (Classical.choose_spec (D.writes a)).2 s h i

variable {D}

theorem Through.restrict (h : D.Through u t) {m} (hm : m ≤ t) : D.Through u m :=
  fun i hi => h i (hi.trans_le hm)

theorem Plays.through (h : D.Plays u) (t) : D.Through u t := fun i _ => h i

theorem Through.fits (h : D.Through u t) : E.Fits t (D.state u t) := by
  induction t with
  | zero => exact E.start
  | succ t ih => exact (D.writes _).fits (ih (h.restrict (by omega))) (h t (by omega))

theorem state_congr {v : ℕ → A} (hh : ∀ i < t, u i = v i) :
    D.state u t = D.state v t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state,state,hh _ (by omega),ih (fun i hi => hh _ (by omega))]

variable (D)

def atCell (l : List E.X) (i : ℕ) : View E.X :=
  window E.blank (fun k => l.getD k E.blank) i

def extend (l : List E.X) (a : A) : List E.X :=
  initial (fun i => D.step a (atCell (E := E) l i)) (l.length+1)

def row (l : List A) : List E.X := l.foldl D.extend [E.render E.init 0]

theorem row_add (l : List A) (a : A) : D.row (l++[a]) = D.extend (D.row l) a := by
  simp [row]

@[simp] theorem length_row (l : List A) : (D.row l).length = l.length+1 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [row_add,extend,ih]

theorem at_initial (z : S) (hz : E.Fits t z) (i) :
    atCell (E := E) (initial (E.render z) (t+1)) i = E.view z i := by
  have he : (fun k => (initial (E.render z) (t+1)).getD k E.blank) = E.render z := by
    funext k
    by_cases h : k < t+1
    · simp [initial,List.getD,h]
    · simp [initial,List.getD,h,hz k (by omega)]
  rw [atCell,he]
  rfl

variable {D}

theorem Through.row (h : D.Through u t) :
    D.row (initial u t) = initial (E.render (D.state u t)) (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht := h.restrict (Nat.le_succ _)
    rw [initial_succ,row_add,extend,ih ht,length_initial,state]
    exact congrArg (fun f => initial f _) (funext fun i => by
      rw [at_initial _ ht.fits,D.advance (h t (by omega))])

theorem Through.view (h : D.Through u t) (i) :
    atCell (E := E) (D.row (initial u t)) i = E.view (D.state u t) i := by
  rw [h.row,at_initial _ h.fits]

variable (D)
def next (l : List A) (a : A) :=
  ∀ i < l.length+2, D.accept a (atCell (E := E) (D.row l) i)

theorem next_iff (h : D.Through u t) (a) :
    D.next (initial u t) a ↔ D.valid a (D.state u t) := by
  simp only [next,length_initial,h.view,accept_iff]
  refine ⟨fun hx i => ?_,fun hx i _ => hx i⟩
  by_cases hi : i < t+2
  · exact hx _ hi
  rw [h.fits.tail (by omega : t+1 < i)]
  exact D.accept_blank _

end Law

end Grid

end Attainable
end
