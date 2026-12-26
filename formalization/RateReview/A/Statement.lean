module

public import Statement

/-!
# Theorem A. Exact complexity and measurability on a four-link allocation line

These definitions state the proof obligations. They assert none of them as facts.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Theorem A. All eight problems on rational data are complete. The same fixed
ellipsoidal system exhibits the eight lower bounds, non-Borel sections, and the
uniform-reserve interval without a Borel choice. A bounded-memory variant is included. -/
def theorem_A_goal : Prop :=
  (∀ τ X, CompleteOn (ordinaryLevel τ X) Input (FeasibleInput τ X)) ∧
  FourLinks Ellipsoid

end Attainable
end
