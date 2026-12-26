module

public import RateReview.A.Statement
public import RateReview.Proofs.Borel.Four

/-! The exact levels and selection properties on the four-link line. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

theorem theorem_A :
    (∀ τ X, CompleteOn (ordinaryLevel τ X) Input (FeasibleInput τ X)) ∧
    FourLinks Ellipsoid := by
  have h := Borel.four Geometry.available_round
  exact ⟨Transfer.ordinary_all h,h⟩

end Attainable
end
