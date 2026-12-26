module

public import RateReview.Proofs.Fan.Routing

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

open Rhythm Offer Offerings Ledger Realize

variable {d : ℕ} {h β : ℚ} {x : Vec d} {p : Plant} {j : Pricing d} {s : Protocol p}
    {i : Fin d} {k n a t : ℕ} {w : Bool} {D : RangeData d} {q : Request d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R : Menu d} {f : Tape d} {B : Amount}

variable {g : Net} {a b : ℕ} {F : Fork g} {T : R.Solver}

variable {hj : OtherEdges g F.a.val F.b.val j} (hw : Model (F := F) hj T M P p)
include hw

theorem necessary (hx : x ∈ pricedRegion p j τ X) :
    ∃ u B, Witness M P T τ X x u B := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨z,hz,hp,hl,hr,hf⟩ := hw.low hs.1
  let u t := (z t).1
  have hc (i t) : charge (transmit T u) i t ≤ cost s (selected (designed hw.toChannel hj).2.2 i) t := by
    let e := selected (designed hw.toChannel hj).2.2 i
    have h := hl (hw.toChannel.link e) t
    rw [Equiv.symm_apply_apply] at h
    rw [charge,← Realize.bits]
    apply Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (bound _ _).1)
    exact Nat.cast_le.mpr ((size hw (z t) i).symm.le.trans h)
  obtain ⟨B,hB,hc'⟩ := from_windows _ hs hc
  refine ⟨u,B,⟨hz,hp⟩,hB,fun hi => (hr (algorithm hs.2.2 hi)).map Prod.fst,hc',?_⟩
  rintro rfl
  exact period_map (hf hs.2.2) Prod.fst

theorem sufficient (hx : 0 ≤ x) (hh : Presents M P R τ X x) :
    x ∈ pricedRegion p j τ X := by
  obtain ⟨v,hv,hp,hc,hf,ha⟩ := hh.run hx T
  obtain ⟨s,hs,he,hr,hq⟩ := hw.high hv (Offer.gap τ) (Offer.clears T M P v) hp
  apply priced (designed hw.toChannel hj).2.2 hw.common hs hx _ (fun h => hr (hc h)) (fun h => hq (hf h)) ha
  intro i t
  rw [cost,he,size hw,Realize.bits]
  rfl


theorem exact_of (β : ℚ) : Exact β M P T p j :=
  ⟨designed hw.toChannel hj,fun _ h => necessary hw h,fun hx hh => sufficient hw hx hh⟩

omit hw in
theorem shared_source {shape : Plant → Prop} (ha : Geometry.Available shape)
    (hr : Room d h β) (hq : Admissible h β w q)
    (F : Fork g) (hj : OtherEdges g F.a.val F.b.val j) :
    ∃ p : Plant, network p = g ∧ BinaryDesign p j ∧ shape p ∧ Realizes q (Fits h β w p j) := by
  obtain ⟨S⟩ := Offerings.assemble hr q hq
  obtain ⟨T⟩ := S.R.plan.book.game.mission.solvable
  change S.R.Solver at T
  obtain ⟨p,_,hp⟩ := Fan.compile ha (load (F := F) hj T) (Scroll.Plan.law T)
    (controller T S.M S.P)
  obtain ⟨hshape,hw⟩ := hp 0
  change Model (F := F) hj T S.M S.P (p 0) at hw
  have he := exact_of hw β
  exact ⟨p 0,hw.net,he.binary,hshape,realized S.prescription (fun _ _ H => fits he H.1 H.2)⟩

end Fan

end Attainable
end
