module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Environment check only. No plant, protocol or paper theorem occurs here. -/
@[expose] public section
namespace RateEnvironment

/-- Exercise a finite simulation, a reduction, finite-stack polynomial time,
descriptive set theory, convexity and the base-two logarithm in the same import closure. -/
def Interfaces : Prop :=
  (∀ (k : ℕ) (c : Nat.Partrec.Code) (n x : ℕ),
    x ∈ Nat.Partrec.Code.evaln k c n → x ∈ c.eval n) ∧
  (∀ p : ℕ → Prop, p ≤₀ p) ∧
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id id) ∧
  (∀ s : Set ℝ, IsClosed s → MeasureTheory.AnalyticSet s) ∧
  (∀ s : Set ℝ, Convex ℝ (convexHull ℝ s)) ∧ Real.logb 2 1 = 0
end RateEnvironment

/-- Local compatibility challenge for the pinned environment. -/
theorem RateEnvironment.smoke : RateEnvironment.Interfaces := by
  sorry
