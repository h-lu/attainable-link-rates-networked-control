module

public import RateReview.Proofs.Queue.Local

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

variable {p : ℕ → ℕ} {e : ℕ → Event Symbol}

def removed (e : ℕ → Event Symbol) : ℕ → ℕ
  | 0 => 0
  | t+1 => removed e t + consume (e t)

def waiting (e : ℕ → Event Symbol) (w : Trace) : ℕ → List Symbol
  | 0 => []
  | t+1 => update (w t) (e t) (waiting e w t)

theorem at_most (e t) : removed e t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [removed,consume]; split <;> omega

theorem contents (e w t) : waiting e w t = (initial w t).drop (removed e t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hl : removed e t ≤ (initial w t).length := by rw [length_initial]; exact at_most _ _
    rw [waiting,update,ih,removed,initial_succ,← List.drop_append_of_le_length hl,List.drop_drop]

theorem no_mark (ht : Timing e 0 v p) (hl : beginAt 0 p i ≤ t) (hu : t ≤ p i) :
    removed e t = removed e (beginAt 0 p i) := by
  induction t,hl using Nat.le_induction with
  | base => rfl
  | succ t hl ih =>
    rw [removed,ih (by omega),ht.wait i t hl hu]
    simp [consume]

theorem at_mark (ht : Timing e 0 v p) (i) : removed e (p i) = i := by
  induction i with
  | zero =>
    rw [no_mark ht (ht.le 0) le_rfl]
    simp [beginAt,removed,ht.start,consume]
  | succ i ih =>
    rw [no_mark ht (ht.le (i+1)) le_rfl,beginAt,removed,ih,ht.atTime]
    simp [consume]

theorem front (ht : Timing e 0 v p) (w : Trace) (i) :
    (waiting e w (p i))[0]? = some (w i) := by
  have hi : i < p i := by have := (ht.first i).trans (ht.le i); omega
  rw [contents,List.getElem?_drop,at_mark ht,add_zero,initial,List.getElem?_map,
    List.getElem?_range hi]; rfl

theorem faithful (ht : Timing e 0 v p) :
    (∀ t, check (e t) (waiting e w t)) ↔ w = v := by
  constructor
  · intro h
    funext i
    exact Option.some.inj ((front ht w i).symm.trans (h _ _ (ht.atTime i)))
  rintro rfl t a ha
  obtain ⟨i,rfl,rfl⟩ := ht.locate ha
  exact front ht _ i

end Queue

end Attainable
end
