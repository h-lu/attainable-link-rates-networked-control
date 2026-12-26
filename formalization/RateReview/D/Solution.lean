module

public import RateReview.D.Statement
public import RateReview.Proofs.Single.Reduction
public import RateReview.Proofs.Merge.Full
public import RateReview.Proofs.Borel.Four

/-! Independent links, shared endpoints and pricing. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Theorem D(1). An effective enumeration of finite rational circulation tests
characterizes the four reserve problems on independent links. A single edge,
including a loop, already suffices for the lower bound at zero rate. -/
theorem theorem_D1 :
  RationalAgreement ∧ FlowEnumeration ∧ IndependentLevels Valid := by
  exact ⟨rational_agreement, flow_enumeration, Single.independent Single.valid_body⟩

theorem independent_polytope : IndependentLevels Polytope :=
  Single.independent Single.poly_body

theorem independent_ellipsoid : IndependentLevels Ellipsoid :=
  Single.independent Single.ell_body

/-- Both orientations of a pair with a shared endpoint, in the original edge order. -/
theorem theorem_D2 : TwoFull Valid :=
  Merge.two_valid

/-- The all-priced change of variables and the same four-link witnesses as in A. -/
theorem theorem_D3 :
    AllPriced Valid ∧ FourLinks Ellipsoid :=
  ⟨Merge.all_valid,Borel.four Geometry.available_round⟩

end Attainable
end
