module

public import RateReview.F.Statement
public import RateReview.Proofs.Guard.Language
public import RateReview.Proofs.ZeroBasis
public import RateReview.Proofs.Trial.Levels

/-! Finite bases, positive burst bounds and the uniform zero-bound algorithm. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-- Below the gap, every fixed-plant region has a finite orthant basis.
Only at zero excess can those bases be found uniformly. -/
theorem theorem_F1 :
  BelowGap Valid := by
  exact ⟨small_fixed _,zero_bases,Guard.nonuniform Geometry.available_boxes (fun _ h _ => h)⟩

theorem below_polytope : BelowGap Polytope :=
  ⟨small_fixed _,zero_bases,Guard.nonuniform Geometry.available_poly (fun _ _ h => h)⟩

theorem below_ellipsoid : BelowGap Ellipsoid :=
  ⟨small_fixed _,zero_bases,Guard.nonuniform Geometry.available_round (fun _ _ h => h)⟩

/-- At and above the gap, the same plant and the same square of prices
serve every row and protocol class. -/
theorem theorem_F2 :
  AtGapOrFinite Valid := by
  exact (Trial.levels Geometry.available_boxes (fun _ h _ => h)).1

/-- Positive bounds permit the reductions with a variable plant, and the
zero-bound algorithm is uniform. -/
theorem theorem_F3 :
  VariablePlant Valid ∧ SameComputable := by
  exact ⟨(Trial.levels Geometry.available_boxes (fun _ h _ => h)).2,same_computable⟩

end Attainable
end
