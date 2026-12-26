module

public import Statement

/-!
# Theorem B. Joint range of four protocol classes

These definitions state the proof obligations. They assert none of them as facts.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Corollary 2.5 and §3.1. Strict attainment and the ambient closure are controlled
by finite tables. The truncated envelope agrees below β for binary peaks. -/
def theorem_B_closure_goal : Prop :=
  CommonClosure ∧ EnvelopeAgreement

/-- Theorem B(1)–(3) and Proposition 7.1. Arbitrary binary systems satisfy the necessary
conditions. Every admissible request has one contractive depth-one realization on
the requested bipartite graph with the four auxiliary links and a box-union target. -/
def theorem_B_goal : Prop :=
  RangeNecessity ∧ RangeRealization Boxes

/-- The non-Borel boundary phenomenon of §§1.2 and 8.1 for Theorem B.
The two rows coincide on one bounded-memory auxiliary-tree realization. -/
def theorem_B_boundary_goal : Prop :=
  BoundarySection Boxes

end Attainable
end
