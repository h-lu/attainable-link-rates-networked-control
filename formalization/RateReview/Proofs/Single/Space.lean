module

public import RateReview.Proofs.Score.Dot
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score


/-- The raw value and the receiver's signed quotation occupy distinct
coordinates even on a loop. The other entries are stored at the sender. -/
inductive Cell (I : Type)
  | fresh
  | raw
  | quote
  | mark
  | store (i : I)
  deriving Fintype

open Cell

abbrev Space (I : Type) := Cell I → ℝ

def space {I : Type} (a b z d : ℝ) (y : I → ℝ) : Space I
  | .fresh => a
  | .raw => b
  | .quote => z
  | .mark => d
  | .store i => y i

def payload {I : Type} (x : Space I) := fun i => x (.store i)

def sign (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

def startAt {I : Type} (b : Bool) : Space I := space (sign b) 0 0 0 (fun _ => 1)

def corner {I : Type} (a z : Bool) (r : ℝ) : Space I :=
  space (sign a * 2) (-sign z * 2) (sign z * 1002) (12+r) (fun _ => -4)

def slack : ℝ := 1/1000

theorem slack_pos : 0 < slack := by norm_num [slack]

def Active {I : Type} (x : Space I) :=
  |x fresh| ≤ 2 + slack ∧ |x raw - x quote| ≤ 1004 + 2*slack ∧
  |x quote| ≤ 1002 + slack ∧ |x mark| ≤ 2 + slack ∧ ∀ i, |x (store i)| ≤ 6

def Last {I : Type} (x : Space I) (d ε : ℝ) :=
  |x fresh| ≤ 2 + ε ∧ |x raw - x quote| ≤ 1004 + 2*ε ∧
  |x quote| ≤ 1002 + ε ∧ |x mark| ≤ 12 - d + ε ∧ ∀ i, |x (store i)| ≤ 4 + ε

structure Body (I : Type) where
  ok : Space I → Prop
  closed : IsCompact {x | ok x}
  formula : ∀ k args, (∀ i, Expr k args (fun _ x => x i)) → Test k args (fun _ x => ok x)
  start : ∀ b, ok (startAt b)
  small : ∀ x, ok x → |x fresh| ≤ 150
  active : ∀ x, Active x → ok x
  last : ∀ d, 0 < d → d ≤ 1 → ∃ ε, 0 < ε ∧ ∀ x, Last x d ε → ok x
  separate : ∀ x, 1010 ≤ |x raw - x quote| → 1000 ≤ |x quote| → ¬ok x
  reject : ∀ a b r, 0 < r → ¬ok (corner a b r)

instance {I : Type} : CoeFun (Body I) (fun _ => Space I → Prop) := ⟨Body.ok⟩

end Single

end Attainable
end
