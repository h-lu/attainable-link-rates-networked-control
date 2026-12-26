module

public import RateReview.Proofs.Merge.Graphs

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

open Offer Offerings Ledger Rhythm

variable {d : ℕ} {h β : ℚ} {x : Vec d} {p : Plant} {j : Pricing d} {s : Protocol p}
    {i : Fin d} {k n a t : ℕ} {w : Bool} {D : RangeData d} {q : Request d}
    {τ : Attainable.Row} {X : Kind} {g : Net} {F : Join g} {C : Clock}
    {I J A B : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J B}
    {R : Menu d} {T : R.Solver} {u : ℕ → Option (Scroll.Plan.Cmd T)}


def alone (F : Join g) (T : R.Solver) (hl : C.width = width (board T))
    (hj : OtherEdges g (F.port false).val (F.port true).val j) : LoadOf F C T where
  len := hl
  ask y e := Fan.route j (y.bind (Scroll.Plan.shows T)) e
  bounds _ _ := Fan.route_bounds ..
  active _ _ _ he := by
    obtain ⟨b,rfl⟩ := he
    apply Fan.route_full hj
    cases b
    · left; rfl
    right; rfl

theorem shared_sink {shape : Plant → Prop} (ha : Geometry.Available shape)
    (hr : Room d h β) (hq : Admissible h β w q)
    (F : Join g) (hj : OtherEdges g (F.port false).val (F.port true).val j) :
    ∃ p : Plant, network p = g ∧ BinaryDesign p j ∧ shape p ∧ Realizes q (Fits h β w p j) := by
  obtain ⟨S⟩ := Offerings.assemble hr q hq
  obtain ⟨T⟩ := S.R.plan.book.game.mission.solvable
  change S.R.Solver at T
  obtain ⟨C,hl,h0,hc⟩ := provision hr.2.2.2 (width (board T)) 0 (Nat.succ_pos _) (Nat.zero_le _)
  let L := alone F T hl hj
  obtain ⟨p,_,hp⟩ := Merge.compile ha L (Scroll.Plan.law T) (controller T S.M S.P)
  obtain ⟨hshape,hw⟩ := hp 0
  have H : Market β L S.M S.P (p 0) j :=
    ⟨hr.1,hc,hw,(Fan.designed hw.toChannel hj).2.2,
      fun y i => Fan.route_hit hj.1 _ _ rfl⟩
  exact ⟨p 0,hw.net,H.binary,hshape,Realize.realized S.prescription
    (fun _ _ h => Fan.fits (H.plain h0) h.1 h.2)⟩

theorem two {shape : Plant → Prop} (ha : Geometry.Available shape) : TwoFull shape := by
  intro d h β hr w q hq g hg a b hi j hj
  rcases split_graph hg hi with ⟨F,rfl,rfl⟩|⟨F,rfl,rfl⟩
  · exact Fan.shared_source ha hr hq F hj
  exact shared_sink ha hr hq F hj

theorem two_valid : TwoFull Attainable.Valid := by
  intro d h β hr w q hq g hg a b hi j hj
  obtain ⟨p,hg,hb,_,hh⟩ := two Geometry.available_boxes d h β hr w q hq g hg a b hi j hj
  exact ⟨p,hg,hb,hb.1,hh⟩

end Merge

end Attainable
end
