module

public import RateReview.Proofs.Borel.Encode

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

open Merge Offer Offerings Gauge

variable {shape : Plant → Prop}

theorem plant (ha : Geometry.Available shape) (b : Bool) :
    ∃ p, Experiment shape p ∧ (b = false → Forgets p) ∧
      ∀ τ, (τ = .base → b = true) → HardLine p τ := by
  obtain ⟨I,A,hI,hA,_,⟨N⟩⟩ := Score.exists_machine (by norm_num : (0:ℚ) < 1/4)
  obtain ⟨T⟩ := (Index.table b).plan.book.game.mission.solvable
  change (Index.table b).Solver at T
  obtain ⟨F,_,_⟩ := of_receiver Line.square (a := 0) (b := 2) (by unfold PairIn; decide) rfl
  obtain ⟨C,D,p,he,hs,W⟩ := Merge.complete ha rfl (β := Line.β) (by norm_num [Line.β])
    (by decide) F T (convert N) trivialMeter
  have hw := Index.represents W he
  obtain ⟨r,hr,h⟩ := Merge.radius W.law (Frame.suitable T _ _)
  refine ⟨p,⟨W.law.valid,W.law.net,W.law.common,W.law.depth,hs,Merge.contracts W.law,
    hw.non_borel,r,hr,selectable W he h,universal W he h⟩,?_,fun _ => hw.hard⟩
  rintro rfl
  exact Merge.forgets W.law (Frame.sleeps (R := Index.table false) rfl T _ _)

/-- One instance realizes all eight levels. Disabling the two meters
gives a second instance retaining the reserve levels with finite memory. -/
theorem four (ha : Geometry.Available shape) : FourLinks shape := by
  obtain ⟨p,hp,_,h⟩ := plant ha true
  obtain ⟨q,hq,hf,h'⟩ := plant ha false
  exact ⟨fun t _ => Transfer.allocation_margins t,⟨p,hp,fun τ => h τ (fun _ => rfl)⟩,
    q,hq,hf rfl,h' .reserve (by simp)⟩

end Borel

end Attainable
end
