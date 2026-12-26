module

public import RateReview.G.Statement
public import RateReview.F.Solution
public import RateReview.Proofs.Cross.Dichotomy
public import RateReview.Proofs.Borel.Four
public import RateReview.Proofs.Merge.Envelope
public import RateReview.Proofs.Line.Section
public import RateReview.Proofs.Slow.Conclusion

/-! Realizations with rational convex targets. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- The constructions of the prescribed regions and sections, with one polytope. -/
theorem theorem_G1_range :
    RangeRealization Polytope ∧ BoundarySection Polytope ∧
    SlowRegion Polytope ∧ TwoFull Polytope ∧ AllPriced Polytope := by
  have ha := Geometry.available_poly
  have hr := Realize.range_realization ha
  exact ⟨hr,Line.section_of ha,Slow.conclusion hr,Merge.two ha,Merge.all_priced ha⟩

/-- The analogous range assertions with one ellipsoid. -/
theorem theorem_G2_G4_range :
    RangeRealization Ellipsoid ∧ BoundarySection Ellipsoid ∧
    TwoFull Ellipsoid ∧ AllPriced Ellipsoid := by
  have ha := Geometry.available_round
  exact ⟨Realize.range_realization ha,Line.section_of ha,Merge.two ha,Merge.all_priced ha⟩

/-- The full graph assertions for a single rational polytope. -/
theorem theorem_G1_graph :
    (∀ τ X, CompleteWith (ordinaryLevel τ X) Input (FeasibleInput τ X)
      (fun n => Polytope (plantPart n))) ∧ FourLinks Polytope ∧ Dichotomy Polytope := by
  have hf := Borel.four Geometry.available_poly
  exact ⟨Transfer.ordinary_shape hf,hf,Cross.shaped Geometry.available_poly Single.poly_body⟩

/-- The fixed-graph dichotomy and both four-link experiments for one ellipsoid. -/
theorem theorem_G2_G3_G4_graph :
    Dichotomy Ellipsoid ∧ FourLinks Ellipsoid ∧
    ∀ τ X, CompleteWith (ordinaryLevel τ X) Input (FeasibleInput τ X)
      (fun n => Ellipsoid (plantPart n)) := by
  have hf := Borel.four Geometry.available_round
  exact ⟨Cross.shaped Geometry.available_round Single.ell_body,hf,Transfer.ordinary_shape hf⟩

/-- Rational polytopes witness all the cumulative bounds. -/
theorem theorem_G1_burst :
  BelowGap Polytope ∧ AtGapOrFinite Polytope ∧ VariablePlant Polytope := by
  exact ⟨below_polytope,Trial.levels Geometry.available_poly (fun _ _ h => h)⟩

/-- The same assertions hold for a single joint rational ellipsoid. -/
theorem theorem_G5 :
  BelowGap Ellipsoid ∧ AtGapOrFinite Ellipsoid ∧ VariablePlant Ellipsoid := by
  exact ⟨below_ellipsoid,Trial.levels Geometry.available_round (fun _ _ h => h)⟩

end Attainable
end
