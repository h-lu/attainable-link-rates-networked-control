module

public import RateReview.E.Statement
public import RateReview.Proofs.Cross.Dichotomy

/-! The fixed graph carries the same two budgets for all four classes. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

theorem theorem_E : Dichotomy Valid := Cross.unrestricted

end Attainable
end
