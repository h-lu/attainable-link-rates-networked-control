module

public import Statement

/-!
# Theorem E. Fixed-graph dichotomy for rational budgets with reserve

These definitions state the proof obligations. They assert none of them as facts.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Theorem E. On every fixed nonempty simple directed graph the reserve levels
depend on endpoint sharing. In the sharing case one choice of two incident edges
at three quarters, with zero elsewhere, works for every class. -/
def theorem_E_goal : Prop :=
  Dichotomy Valid

end Attainable
end
