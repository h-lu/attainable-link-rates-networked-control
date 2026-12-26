module

public import RateReview.Proofs.Realize.Bound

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

def alphabet (i : Fin d) : Rhythm.Output d → ℕ
  | none => 2
  | some b => if b i then 2 else 1

theorem bound (i : Fin d) (y) : 1 ≤ alphabet i y ∧ alphabet i y ≤ 2 := by
  cases y with
  | none => simp [alphabet]
  | some y => cases he : y i <;> simp [alphabet,he]

theorem bits (i : Fin d) (y) : Real.logb 2 (alphabet i y) = Rhythm.cost i y := by
  cases y with
  | none => simp [alphabet]
  | some b =>
    cases he : b i <;> simp [alphabet,Rhythm.cost,Dial.bit,he]

variable {g : Net} {L : Hub g} {T : R.Solver}

def plan (L : Hub g) (hd : g.links.length = d) (T : R.Solver) :=
  L.plan (fun z i => alphabet (Fin.cast hd i) (z.1.bind (Scroll.Plan.shows T)))
    (le_refl 2) fun _ _ => bound ..

abbrev Model (L : Hub g) (hd : g.links.length = d) (T : R.Solver)
    (M : Speed.Meter I A) (P : Speed.Meter J C) (p : Plant) :=
  Realization (plan L hd T) (Scroll.Plan.law T) (controller T M P) 0 p

variable {hd : g.links.length = d} (hw : Model L hd T M P p)
include hw

theorem binary : BinaryDesign p (firstEdges d) := by
  refine ⟨hw.valid,hw.common,fun _ _ he => Fin.ext he,fun i => ?_⟩
  rw [hw.graph]
  have hi := i.isLt
  simp only [Hub.net,attach,List.length_append,List.length_cons,List.length_nil,firstEdges]
  omega

theorem size (z : Guard.Call (Scroll.Plan.Cmd T)) (i : Fin d) :
    (plan L hd T).size z (hw.toChannel.link (selected (binary hw).2.2 i)) =
      alphabet i (z.1.bind (Scroll.Plan.shows T)) := by
  let e := hw.toChannel.link (selected (binary hw).2.2 i)
  have he : e.val < g.links.length := by rw [hd]; exact i.isLt
  change L.lift (fun v => alphabet (Fin.cast hd v) _) e = _
  rw [Hub.lift,dite_eq_left he]
  rfl

theorem necessary (hx : x ∈ pricedRegion p (firstEdges d) τ X) :
    ∃ u B, Witness M P T τ X x u B := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨z,hz,hp,hl,hr,hf⟩ := hw.low hs.1
  let u t := (z t).1
  have hc (i t) : charge (transmit T u) i t ≤ cost s (selected (binary hw).2.2 i) t := by
    let e := selected (binary hw).2.2 i
    have h := hl (hw.toChannel.link e) t
    rw [Equiv.symm_apply_apply] at h
    rw [charge,← bits]
    apply Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (bound _ _).1)
    exact Nat.cast_le.mpr ((size hw (z t) i).symm.le.trans h)
  obtain ⟨B,hB,hc'⟩ := from_windows _ hs hc
  refine ⟨u,B,⟨hz,hp⟩,hB,fun hi => (hr (algorithm hs.2.2 hi)).map Prod.fst,hc',?_⟩
  rintro rfl
  exact period_map (hf hs.2.2) Prod.fst

theorem sufficient (hx : 0 ≤ x) (hh : Presents M P R τ X x) :
    x ∈ pricedRegion p (firstEdges d) τ X := by
  obtain ⟨v,hv,hp,hc,hf,ha⟩ := hh.run hx T
  obtain ⟨s,hs,he,hr,hq⟩ := hw.high hv (Offer.gap τ) (Offer.clears T M P v) hp
  apply priced (binary hw).2.2 hw.common hs hx _ (fun h => hr (hc h)) (fun h => hq (hf h)) ha
  intro i t
  rw [cost,he,size hw,bits]
  rfl

end Realize

end Attainable
end
