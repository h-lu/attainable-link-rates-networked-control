module

public import RateReview.Proofs.Token.Series

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

def tape : Screen (List Symbol) where
  X := Option Symbol
  blank := none
  init := []
  render l i := l[i]?
  start := by simp

def check (e : Event Symbol) (l : List Symbol) :=
  ∀ a, e = .mark a → l[0]? = some a

def consume (e : Event Symbol) := if ∃ a, e = .mark a then 1 else 0
def update (a : Symbol) (e : Event Symbol) (l : List Symbol) := (l ++ [a]).drop (consume e)

theorem tests (e) : tape.Tests (check e) := by
  refine ⟨fun x => x.first = true → ∀ a, e = .mark a → x.here = some a,by simp [solid],fun l =>
    ⟨fun h i hi => ?_,fun h => h 0 rfl⟩⟩
  cases i
  · exact h
  contradiction

def insertAt (a : Symbol) (first : Bool) (prev here : Option Symbol) :=
  if here = none ∧ (first = true ∨ prev ≠ none) then some a else here

theorem insert_eq (a : Symbol) (l : List Symbol) (i : ℕ) :
    insertAt a (decide (i=0)) (if i=0 then none else l[i-1]?) l[i]? = (l ++ [a])[i]? := by
  have he : (i=0 ∨ (if i=0 then none else l[i-1]?) ≠ none) ↔ i ≤ l.length := by
    by_cases hi : i = 0
    · simp [hi]
    simp only [hi,ite_false,false_or,ne_eq,List.getElem?_eq_none_iff]
    omega
  simp only [insertAt,decide_eq_true_eq,he,List.getElem?_eq_none_iff,List.getElem?_append]
  rcases lt_trichotomy i l.length with hi|rfl|hi
  · simp [hi,hi.not_ge]
  · simp
  rw [ite_eq_right (by omega),ite_eq_right (by omega),List.getElem?_eq_none (by omega),
    List.getElem?_eq_none (by simp; omega)]

theorem writes (a e) : tape.Writes (check e) (update a e) := by
  refine ⟨fun x => if consume e = 0 then insertAt a x.first x.left x.here
    else insertAt a false x.here x.right,?_,fun l _ i => ?_⟩
  · simp [insertAt,solid,tape]
  change (if _ then insertAt a (decide (i=0)) (if i=0 then none else l[i-1]?) l[i]?
    else insertAt a false l[i]? l[i+1]?) = ((l++[a]).drop (consume e))[i]?
  rw [List.getElem?_drop]
  by_cases h : consume e = 0
  · rw [ite_eq_left h,h,zero_add,insert_eq]
  have hh : consume e = 1 := by unfold consume at *; split_ifs at * <;> omega
  rw [ite_eq_right h,hh,Nat.add_comm 1]
  simpa using insert_eq a l (i+1)

end Queue

end Attainable
end
