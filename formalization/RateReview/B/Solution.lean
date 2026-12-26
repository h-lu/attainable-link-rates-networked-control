module

public import RateReview.B.Statement
public import RateReview.Proofs.Pricing
public import RateReview.Proofs.Realize.Range
public import RateReview.Proofs.Line.Section

/-! Finite tables and the joint range of the protocol classes. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

/-- Corollary 2.5 and §3.1. Strict attainment and the ambient closure are controlled
by finite tables. The truncated envelope agrees below β for binary peaks. -/
theorem theorem_B_closure :
  CommonClosure ∧ EnvelopeAgreement := by
  exact ⟨common_closure, envelope_agreement⟩

/-- The necessary conditions and the three prescriptions with box-union targets. -/
theorem theorem_B :
    RangeNecessity ∧ RangeRealization Boxes :=
  ⟨range_necessity,Realize.range_realization Geometry.available_boxes⟩

/-- Both specifications on one bounded-memory system have a non-Borel section. -/
theorem theorem_B_boundary : BoundarySection Boxes :=
  Line.section_of Geometry.available_boxes

end Attainable
end
