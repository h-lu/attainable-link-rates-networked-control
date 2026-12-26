module

public import RateReview.Proofs.Merge.Full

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


def all (F : Join g) (hd : g.links.length=d) (T : R.Solver)
    (hl : C.width = width (board T)) (he : C.extra=C.width) : LoadOf F C T where
  len := hl
  ask y e := Realize.alphabet (Fin.cast hd e) (y.bind (Scroll.Plan.shows T))
  bounds _ _ := Realize.bound ..
  active z hz _ _ := by
    have hb : z.bill = none := by
      cases z with
      | wait => rfl
      | row i a y =>
        simp only [Tick.fires,slot] at hz
        rw [Tick.bill,ite_eq_left (by have := C.positive; omega)]
    rw [hb]; rfl

theorem complete {shape : Plant → Prop} (ha : Geometry.Available shape)
    (hd : g.links.length = d) (hβ : β < 1) (hp : 0 < d)
    (F : Join g) (T : R.Solver) [Fintype A] [Fintype B]
    (M : Speed.Meter I A) (P : Speed.Meter J B) :
    ∃ (C : Clock) (L : LoadOf F C T) (p : Plant), C.extra=C.width ∧
      shape p ∧ Market β L M P p (firstEdges d) := by
  obtain ⟨C,hl,he,hc⟩ := provision hβ (width (board T)) _ (Nat.succ_pos _) le_rfl
  let L := all F hd T hl (he.trans hl.symm)
  obtain ⟨p,_,hw⟩ := Merge.compile ha L (Scroll.Plan.law T) (controller T M P)
  obtain ⟨hs,hw⟩ := hw 0
  have hj : Distinguished (p 0) (firstEdges d) := by
    refine ⟨fun _ _ h => Fin.ext h,fun i => ?_⟩
    rw [hw.graph,hd]
    exact i.isLt
  exact ⟨C,L,p 0,he.trans hl.symm,hs,hp,hc,hw,hj,fun _ _ => rfl⟩

namespace Market
variable {L : LoadOf F C T} (W : Market β L M P p (firstEdges d)) (he : C.extra=C.width)
include W he

theorem charge_all (hx : x ∈ subpeak d β)
    (hh : phi x ∈ pricedRegion p (firstEdges d) τ X) : ∃ u B, Witness M P T τ X x u B :=
  W.low hx (by rw [double he]; exact hh)

theorem set_all (hx : 0 ≤ x) (hh : Presents M P R τ X x) :
    phi x ∈ pricedRegion p (firstEdges d) τ X :=
  double he x ▸ W.high hx hh

end Market

end Merge

end Attainable
end
