module

public import Env.Statement

/-! The sole local proof is a library compatibility check. -/
public section

/-- Check that the selected library declarations can be used together. -/
theorem RateEnvironment.smoke : RateEnvironment.Interfaces :=
  ⟨fun _ _ _ _ h => Nat.Partrec.Code.evaln_sound h, manyOneReducible_refl,
   ⟨Turing.idComputableInPolyTime id⟩, fun _ hs => hs.analyticSet,
   fun _ => convex_convexHull ℝ _, Real.logb_one⟩
