module

public import RateReview.Proofs.Merge.All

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


theorem up_to {y : Vec d} (hx : x ∈ subpeak d β) (hy : StrictlyBelow x y) :
    ∃ z ∈ subpeak d β, StrictlyBelow x z ∧ z ≤ y := by
  let z i := (x i+min (y i) (β:ℝ))/2
  have hh (i) := lt_min (hy i) (hx i).2
  have hl : StrictlyBelow x z := fun i => by unfold z; linarith [hh i]
  have hz : z ∈ subpeak d β := by
    intro i
    refine ⟨(hx i).1.trans (hl i).le,?_⟩
    unfold z; linarith [hh i,min_le_right (y i) (β:ℝ)]
  exact ⟨z,hz,hl,fun i => by unfold z; linarith [hh i,min_le_left (y i) (β:ℝ)]⟩

namespace Market

variable {L : LoadOf F C T} (W : Market β L M P p (firstEdges d)) (he : C.extra=C.width)
    (H : Data h β w D) (hr : Ready M P R τ h β w D)

include W he H hr

theorem below (hx : x ∈ subpeak d β)
    (hu : phi x ∈ closure (pricedRegion p (firstEdges d) τ X)) : x ∈ D.K := by
  rw [← H.core.1.closure_eq]
  apply closure_from_above
  intro y hy
  obtain ⟨z,hz,hxz,hzy⟩ := up_to hx hy
  have hh : StrictlyBelow (phi x) (phi z) := fun i => by unfold phi; linarith [hxz i]
  obtain ⟨v,hv,hv'⟩ := below_of_closure hu hh
  obtain ⟨u,B,hw⟩ := W.charge_all he hz
    (priced_upper _ _ _ _ (show v ≤ phi z from fun i => (hv' i).le) hv)
  have hk := hw.toValidated.contained H.domain hr.rules hw.rates
  exact H.upper hzy (back (hz ⟨0,W.positive⟩).2 hk)

theorem above (hx : x ∈ subpeak d β) (hu : x ∈ D.K) :
    phi x ∈ closure (pricedRegion p (firstEdges d) τ X) := by
  apply closure_from_above
  intro y hy
  have hh : StrictlyBelow x (fun i => 2*y i-1) := by
    intro i
    have := hy i
    unfold phi at this
    linarith
  obtain ⟨z,hz,hxz,hzy⟩ := up_to hx hh
  have hl : phi z ≤ y := fun i => by unfold phi; linarith [hzy i]
  exact priced_upper _ _ _ _ hl (W.set_all he (fun i => (hz i).1)
    (hr.open_set _ _ ⟨hz,strict H.upper hu hxz⟩))

theorem transformed : TransformedFits h w p τ D := by
  have hsub : box d h ⊆ subpeak d β := fun x hx i => ⟨(hx i).1,H.location hx i⟩
  intro X hi
  constructor
  · ext y
    constructor
    · rintro ⟨hu,x,hx,rfl⟩
      obtain ⟨u,B,hw⟩ := W.charge_all he (hsub hx) hu
      exact ⟨x,hr.toSound.member H hi hw hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    have hb := (H.boxed hi hx).1
    exact ⟨W.set_all he (fun i => (hb i).1) (hr.complete _ hi _ hx),x,hb,rfl⟩
  ext y
  constructor
  · rintro ⟨hu,x,hx,rfl⟩
    exact ⟨x,⟨hx,W.below he H hr (hsub hx) hu⟩,rfl⟩
  rintro ⟨x,⟨hx,hu⟩,rfl⟩
  exact ⟨W.above he H hr (hsub hx) hu,x,hx,rfl⟩

end Market

theorem all_priced {shape : Plant → Prop} (ha : Geometry.Available shape) :
    AllPriced shape := by
  rintro d h β hr w q hq g hg hd ⟨a,b,hi,hh⟩
  obtain ⟨F,_⟩ := of_receiver hg hi hh
  obtain ⟨S⟩ := Offerings.assemble hr q hq
  obtain ⟨T⟩ := S.R.plan.book.game.mission.solvable
  change S.R.Solver at T
  obtain ⟨C,L,p,he,hs,H⟩ := complete ha hd hr.2.2.2 hr.1 F T S.M S.P
  exact ⟨p,H.law.net,H.binary,hs,Realize.realized S.prescription
    (fun _ _ h => H.transformed he h.1 h.2),
    fun D he => forgets H.law (sleeps (S.memory D he) T S.M S.P)⟩

theorem all_valid : AllPriced Attainable.Valid := by
  intro d h β hr w q hq g hg hd hh
  obtain ⟨p,hg,hb,_,he,hs⟩ := all_priced Geometry.available_boxes d h β hr w q hq g hg hd hh
  exact ⟨p,hg,hb,hb.1,he,hs⟩

end Merge

end Attainable
end
