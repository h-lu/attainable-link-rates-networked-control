module

public import Statement

/-!
# Theorem G. Realization with a single convex target

These definitions state the proof obligations. They assert none of them as facts.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Theorem G(1) for B, C and the range clauses of D. Use one compact rational
polytope of nonempty interior for each witness, with the original graph, memory,
measurement, depth and contraction requirements wherever specified. -/
def theorem_G1_range_goal : Prop :=
  RangeRealization Polytope ∧ BoundarySection Polytope ∧
  SlowRegion Polytope ∧ TwoFull Polytope ∧ AllPriced Polytope

/-- Theorems G(2) and G(4), range clauses. A joint ellipsoid suffices for every
admissible request, including the distance alternative and the boundary example. The two-link
transfer with two full prices imposes no contraction or memory condition. -/
def theorem_G2_G4_range_goal : Prop :=
  RangeRealization Ellipsoid ∧ BoundarySection Ellipsoid ∧
  TwoFull Ellipsoid ∧ AllPriced Ellipsoid

/-- Theorem G(1) for A, the hardness clauses of D and the fixed-graph dichotomy E.
All reductions land in systems with one full-dimensional rational polytope. -/
def theorem_G1_graph_goal : Prop :=
  (∀ τ X, CompleteWith (ordinaryLevel τ X) Input (FeasibleInput τ X)
    (fun n => Polytope (plantPart n))) ∧ FourLinks Polytope ∧ Dichotomy Polytope

/-- Theorem G(2)–(4). The entire graph dichotomy, including the finite-state
one-edge lower bound, holds with one joint ellipsoid. So do both rows of A on
exactly four edges, including contraction and the separate bounded-memory witness. -/
def theorem_G2_G3_G4_graph_goal : Prop :=
  Dichotomy Ellipsoid ∧ FourLinks Ellipsoid ∧
  ∀ τ X, CompleteWith (ordinaryLevel τ X) Input (FeasibleInput τ X)
    (fun n => Ellipsoid (plantPart n))

/-- Theorem G(1) for F. A full-dimensional rational polytope suffices for the
hardness and fixed-plant assertions with the same quantifiers on P and B. -/
def theorem_G1_burst_goal : Prop :=
  BelowGap Polytope ∧ AtGapOrFinite Polytope ∧ VariablePlant Polytope

/-- Theorem G(5). The fixed-plant and hardness assertions of F persist for a single
joint rational ellipsoid with no restriction on dimension or mixed quadratic terms. -/
def theorem_G5_goal : Prop :=
  BelowGap Ellipsoid ∧ AtGapOrFinite Ellipsoid ∧ VariablePlant Ellipsoid

end Attainable
end
