module

public import RateReview.Proofs.Design.Hull
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


/-- The resettable finite records, the independent inputs and the coordinates
of the product test occupy disjoint blocks. Each forbidden joint event has
one signal per vertex and a separate unread selector. -/
structure Layout where
  F : Type
  M : Type
  J : Type
  V : Type
  Y : Type
  [freshFin : Fintype F]
  [memFin : Fintype M]
  [eventFin : Fintype J]
  [nodeFin : Fintype V]
  [storeFin : Fintype Y]
  [inh : Nonempty V]
  H : ℕ
  large : 100 * (Fintype.card V + 1) ≤ H

attribute [instance] Layout.freshFin Layout.memFin Layout.eventFin Layout.nodeFin
  Layout.storeFin Layout.inh

inductive Label (S : Layout)
  | fresh (i : S.F)
  | mem (i : S.M)
  | gate (j : S.J) (v : S.V)
  | aux (j : S.J)
  | store (i : S.Y)
  | score
  deriving Fintype

open Label
variable {S : Layout}

abbrev Space (S : Layout) := Label S → ℝ
abbrev Codes (S : Layout) := Label S → ℚ

def frame (a : S.F → ℝ) (m : S.M → ℝ) (g : S.J → S.V → ℝ) (u : S.J → ℝ)
    (y : S.Y → ℝ) (z : ℝ) : Space S
  | fresh i => a i
  | mem i => m i
  | gate j v => g j v
  | aux j => u j
  | store i => y i
  | score => z

def sumGate (x : Space S) (j : S.J) : ℝ := ∑ v, x (gate j v)

/-- Input coordinates are always bounded on the entire initial set. -/
def radius (S : Layout) := 4 * (Fintype.card S.F + 1)

theorem H_large (S : Layout) : 100 * ((Fintype.card S.V : ℝ)+1) ≤ S.H :=
  by exact_mod_cast S.large
theorem H_ge (S : Layout) : (100:ℝ) ≤ S.H := by
  linarith [H_large S,Nat.cast_nonneg (α := ℝ) (Fintype.card S.V)]

theorem radius_ge (S : Layout) : (4:ℝ) ≤ radius S := by
  unfold radius
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card S.F)]

structure Start (x : Space S) : Prop where
  inputs : ∀ i, |x (fresh i)| ≤ 1
  memory : ∀ i, |x (mem i)| ≤ S.H
  events : ∀ j v, x (gate j v) = -(S.H : ℝ)
  selectors : ∀ j, x (aux j) = 0
  payload : ∀ i, x (store i) = 0
  marker : x score = 0

def initialState (S : Layout) : Space S := frame 0 0 (fun _ _ => -S.H) 0 0 0

theorem initial_start (S : Layout) : Start (initialState S) := by
  constructor <;> intros <;> simp [initialState,frame]

/-- The point being tested already includes the unit depth perturbation.
The extra radius δ must vanish at exact comparison, i.e. when slack s is zero. -/
structure Good (x : Space S) (δ s : ℝ) : Prop where
  inputs : ∀ i, |x (fresh i)| ≤ 2 + δ
  memory : ∀ i, |x (mem i)| ≤ S.H + 2 + δ
  events : ∀ j v, |x (gate j v)| ≤ S.H + 2 + δ
  selectors : ∀ j, |x (aux j)| ≤ 2 + δ
  disabled : ∀ j, sumGate x j ≤ -1
  blend : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (∀ i, |x (store i)| ≤ 3+5*a+δ) ∧ |x score| ≤ 8-a-s

structure Violation (x : Space S) (j : S.J) : Prop where
  inputs : ∀ i, |x (fresh i)| = 2
  positive : ∀ v, 1 ≤ x (gate j v)
  selected : x (aux j) = 2
  others : ∀ k, k ≠ j → x (aux k) = -2

structure Overflow (x : Space S) : Prop where
  inputs : ∀ i, |x (fresh i)| = 2
  memory : ∀ i, S.H + 2 ≤ |x (mem i)|
  events : ∀ j v, S.H + 2 ≤ |x (gate j v)|
  selectors : ∀ j, x (aux j) = -2
  payload : ∀ i, 3 ≤ |x (store i)|
  marker : 8 < x score

structure Body (S : Layout) where
  ok : Space S → Prop
  compact : IsCompact {x | ok x}
  formula : ∀ k args, (∀ i, Expr k args (fun _ x => x i)) → Test k args (fun _ x => ok x)
  start : ∀ x, Start x → ok x
  small : ∀ x, ok x → ∀ i, |x (fresh i)| ≤ radius S
  margin : ℝ
  pos : 0 < margin
  le : margin ≤ 1/2
  allow : ∀ x δ s, 0 ≤ δ → 0 ≤ s → s ≤ 1 → δ ≤ margin * s → Good x δ s → ok x
  reject : ∀ x j, Violation x j → ¬ok x
  excess : ∀ x, Overflow x → ¬ok x

instance : CoeFun (Body S) (fun _ => Space S → Prop) := ⟨Body.ok⟩

theorem Violation.sum {x : Space S} {j : S.J} (h : Violation x j) :
    1 ≤ sumGate x j :=
  le_trans (by simpa using (show (1 : ℝ) ≤ Fintype.card S.V from
    by exact_mod_cast Fintype.card_pos (α := S.V)))
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h.positive i)

end Geometry

end Attainable
end
