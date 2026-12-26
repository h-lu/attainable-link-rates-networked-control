module

public import Statement

/-!
# Theorem F. A sharp threshold for cumulative excess

These definitions state the proof obligations. They assert none of them as facts.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Theorem F(1). Below the gap the eight regions have finite closed orthant bases
and each fixed plant admits rational decisions. Exactly zero allows uniform bases. -/
def theorem_F1_goal : Prop :=
  BelowGap Valid

/-- Theorem F(2). The fixed-bound rows include equality at the gap, with four variable
prices and constant margins on one plant. The unspecified finite-bound rows also
admit a common fixed plant. -/
def theorem_F2_goal : Prop :=
  AtGapOrFinite Valid

/-- Theorem F(3) and the C = D clause of F(2). The plant-input problems have the
fixed-bound levels for every positive bound, already at binary peak. Zero is
uniformly decidable. C and D coincide on real budgets. -/
def theorem_F3_goal : Prop :=
  VariablePlant Valid ∧ SameComputable

end Attainable
end
