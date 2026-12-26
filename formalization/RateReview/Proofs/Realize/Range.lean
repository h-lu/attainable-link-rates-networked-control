module

public import RateReview.Proofs.Realize.Links

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Realize
open Effective Grid Rhythm Offer Offerings Ledger Wire Branch

variable {d : ℕ} {h β : ℚ} {x : Vec d} {p : Plant} {j : Pricing d} {s : Protocol p}
    {i : Fin d} {k n a t : ℕ} {w : Bool} {D : RangeData d} {q : Request d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R : Menu d} {f : Tape d} {B : Amount}

theorem convex_generated {K : Set (Vec d)} (hg : Generated β K) : Convex ℝ K := by
  obtain ⟨L,_,_,rfl⟩ := hg
  exact envelope_convex _

theorem generated_min {K Z : Set (Vec d)} (hg : Generated β K)
    (hc : IsClosed Z) (hu : IsUpperSet Z) (hv : Convex ℝ Z)
    (hm : ∀ x ∈ subpeak d β, x ∈ K → x ∈ Z) : K ⊆ Z := by
  obtain ⟨L,_,hl,rfl⟩ := hg
  apply envelope_min _ hc hu hv
  rintro x ⟨b,hb,rfl⟩
  exact hm _ (fun i => ⟨(hl b hb i).1.le,(hl b hb i).2⟩)
    (envelope_contains _ ⟨b,hb,rfl⟩)

variable {g : Net} {L : Hub g} {T : R.Solver}

variable {hd : g.links.length = d} (hw : Model L hd T M P p)
    (H : Data h β w D) (hr : Ready M P R τ h β w D)

include hw H hr

theorem table : tableEnvelope p (firstEdges d) τ β = D.K := by
  apply Subset.antisymm
  · apply envelope_min _ H.core.1 H.upper (convex_generated H.generated)
    rintro x ⟨b,rfl,hb,z,hz,he⟩
    have hx : point b ∈ pricedRegion p (firstEdges d) τ .A :=
      priced_upper _ _ _ _ (show extractRates p (firstEdges d) z ≤ point b from
        fun i => (he i).le) (extract_region (binary hw) (means_subset_region hw.valid _ _ hz))
    obtain ⟨u,B,hu⟩ := necessary hw hx
    let i : Fin d := ⟨0,H.room.1⟩
    exact back (hb i).2 (hu.toValidated.contained H.domain hr.rules hu.rates)
  · apply generated_min H.generated isClosed_closure (envelope_upper _) (envelope_convex _)
    intro x hx hx'
    apply priced_subset_table (X := .A) (binary hw) hx
    apply closure_from_above
    intro y hy
    let z : Vec d := fun i => (x i + min (y i) (β:ℝ))/2
    have hh (i) := lt_min (hy i) (hx i).2
    have hl : StrictlyBelow x z := fun i => by unfold z; linarith [hh i]
    have hz : z ∈ subpeak d β := by
      intro i
      refine ⟨(hx i).1.trans (hl i).le,?_⟩
      unfold z; linarith [hh i,min_le_right (y i) (β:ℝ)]
    have hzy : z ≤ y := fun i => by unfold z; linarith [hh i,min_le_left (y i) (β:ℝ)]
    exact priced_upper _ _ _ _ hzy (sufficient hw (fun i => (hz i).1)
      (hr.open_set _ _ ⟨hz,strict H.upper hx' hl⟩))

theorem fits : Fits h β w p (firstEdges d) τ D := by
  refine ⟨table hw H hr,fun X hi => ?_⟩
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨u,B,hu⟩ := necessary hw hx'
    exact hr.toSound.member H hi hu hx
  intro hx
  have hb := (H.boxed hi hx).1
  exact ⟨hb,sufficient hw (fun i => (hb i).1) (hr.complete _ hi _ hx)⟩

omit hw H hr in
theorem realized {F G : Attainable.Row → RangeData d → Prop}
    (ha : Realizes q F) (hb : ∀ τ D, F τ D → G τ D) : Realizes q G := by
  cases q with
  | reserveOnly D => exact ⟨hb _ _ ha.1,hb _ _ ha.2⟩
  | baseOnly D => exact hb _ _ ha
  | joint D E => exact ⟨hb _ _ ha.1,hb _ _ ha.2⟩

omit hw H hr in
theorem range_realization {shape : Plant → Prop} (ha : Geometry.Available shape) :
    RangeRealization shape := by
  intro d h β hroom w q hq g hg hd
  obtain ⟨S⟩ := Offerings.assemble hroom q hq
  obtain ⟨T⟩ := S.R.plan.book.game.mission.solvable
  change S.R.Solver at T
  obtain ⟨L⟩ := hub_exists hg (hd.symm ▸ hroom.1)
  obtain ⟨p,_,hp⟩ := Branch.compile ha (plan L hd T) (Scroll.Plan.law T) (controller T S.M S.P)
  obtain ⟨hshape,hw⟩ := hp 0
  change Model L hd T S.M S.P (p 0) at hw
  exact ⟨p 0,⟨⟨L.edge,L.mem,hw.net⟩,hw.valid,hw.common,hw.depth,hw.measured,hshape,hw.contracts⟩,
    (binary hw).2.2,realized S.prescription (fun _ _ H => fits hw H.1 H.2),
    fun D he => hw.forgets (Offer.forgets (S.memory D he) T S.M S.P)⟩

end Realize

end Attainable
end
