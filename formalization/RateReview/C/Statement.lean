module

public import Statement

/-!
# Theorem C. Computable closed regions with arbitrarily slow window bounds

These definitions state the proof obligations. They assert none of them as facts.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Theorem C. Given any uniform computable positive array, a single effectively
approximable region enforces eventual domination for every realization and admits
the simultaneous rational-point witness. The last clause assumes coverage of all
positive primitive recursive functions. -/
def theorem_C_goal : Prop :=
  SlowRegion Valid

end Attainable
end
