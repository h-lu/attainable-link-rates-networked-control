module

public import RateReview.Proofs.Grid.Decision

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Probe
open Effective Score Grid


abbrev Bits := ℕ → Bool

def update (t i : ℕ) (b : Bool) := if b then t+1 else i

def cursor (b : Bits) : ℕ → ℕ
  | 0 => 0
  | t+1 => update t (cursor b t) (b t)

def query (i : ℕ) : Bits := fun t => decide (i=t+1)

theorem cursor_le (b : Bits) (t) : cursor b t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [cursor,update]
    split <;> omega

theorem at_query {i t : ℕ} (hi : i ≤ t) : cursor (query i) t = i := by
  induction t with
  | zero => exact (Nat.eq_zero_of_le_zero hi).symm
  | succ t ih =>
    simp only [cursor,update,query,decide_eq_true_eq]
    split
    · omega
    · exact ih (by omega)

structure Pair where
  origin : Bool
  last : Bool
  other : Bool
  same : Bool
  left : Bool
  right : Bool
  deriving Fintype

def label (t i j : ℕ) : Pair :=
  ⟨decide (i=0),decide (i=t),decide (j=t),decide (i=j),
    decide (j+1=i),decide (i+1=j)⟩

def Pair.step (q : Pair) (a b : Bool) : Pair :=
  ⟨!a && q.origin,a,b,if a || b then a && b else q.same,
    if a then !b && q.other else !b && q.left,
    if b then !a && q.last else !a && q.right⟩

theorem step_label {i j t : ℕ} (hi : i ≤ t) (hj : j ≤ t) (a b : Bool) :
    (label t i j).step a b = label (t+1) (update t i a) (update t j b) := by
  have h₁ : i ≠ t+1 := by omega
  have h₂ : j ≠ t+1 := by omega
  have h₃ : t+1+1 ≠ i := by omega
  have h₄ : t+1+1 ≠ j := by omega
  cases a <;> cases b <;> simp [Pair.step,label,update,h₁,h₂,h₂.symm,h₃,h₄]

def compareAt (a b : Bits) (t : ℕ) := label t (cursor a t) (cursor b t)

theorem compare_succ (a b : Bits) (t) :
    compareAt a b (t+1) = (compareAt a b t).step (a t) (b t) :=
  (step_label (cursor_le a t) (cursor_le b t) _ _).symm

end Probe

end Attainable
end
