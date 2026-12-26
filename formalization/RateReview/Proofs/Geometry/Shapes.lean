module

public import RateReview.Proofs.Geometry.Slack

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


def Available (shape : Plant → Prop) :=
  ∀ S, ∃ B : Body S, ∀ {U : Type} [Fintype U] {g : Net} {D : Plan g (Label S) U}
    {P n : ℕ} {p : Plant}, Compiled D P n p →
    (∀ x, D.inside n x ↔ B x) → shape p

theorem available_boxes : Available Boxes :=
  fun S => ⟨boxes S,fun h => compiled_boxes h⟩

theorem available_poly : Available Polytope :=
  fun S => ⟨parallel S,fun h => compiled_parallel h⟩

theorem available_round : Available Ellipsoid := by
  intro S
  obtain ⟨D⟩ := scale_exists S
  obtain ⟨W,hW⟩ := D.big_exists
  exact ⟨D.ellipsoid hW,fun h => D.round_ellipsoid h hW⟩

end Geometry

end Attainable
end
