module

public import RateReview.Proofs.Fan.Compile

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

variable {T : R.Solver}

structure Exact (β : ℚ) (M : Speed.Meter I A) (P : Speed.Meter J C)
    {R : Menu d} (T : R.Solver) (p : Plant) (j : Pricing d) : Prop where
  binary : BinaryDesign p j
  low : ∀ {x τ X}, x ∈ subpeak d β → x ∈ pricedRegion p j τ X →
    ∃ u B, Witness M P T τ X x u B
  high : ∀ {x τ X}, 0 ≤ x → Presents M P R τ X x → x ∈ pricedRegion p j τ X

variable (hw : Exact β M P T p j)
    (H : Data h β w D) (hr : Ready M P R τ h β w D)

include hw H hr

theorem table : tableEnvelope p j τ β = D.K := by
  apply Subset.antisymm
  · apply envelope_min _ H.core.1 H.upper (convex_generated H.generated)
    rintro x ⟨b,rfl,hb,z,hz,he⟩
    have hx : point b ∈ pricedRegion p j τ .A :=
      priced_upper _ _ _ _ (show extractRates p j z ≤ point b from
        fun i => (he i).le) (extract_region (hw.binary) (means_subset_region hw.binary.1 _ _ hz))
    obtain ⟨u,B,hu⟩ := hw.low (fun i => ⟨(hb i).1.le,(hb i).2⟩) hx
    let i : Fin d := ⟨0,H.room.1⟩
    exact back (hb i).2 (hu.toValidated.contained H.domain hr.rules hu.rates)
  · apply generated_min H.generated isClosed_closure (envelope_upper _) (envelope_convex _)
    intro x hx hx'
    apply priced_subset_table (X := .A) (hw.binary) hx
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
    exact priced_upper _ _ _ _ hzy (hw.high (fun i => (hz i).1)
      (hr.open_set _ _ ⟨hz,strict H.upper hx' hl⟩))

theorem fits : Fits h β w p j τ D := by
  refine ⟨table hw H hr,fun X hi => ?_⟩
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨u,B,hu⟩ := hw.low (fun i => ⟨(hx i).1,(hx i).2.trans_lt (by exact_mod_cast H.room.2.2.1)⟩) hx'
    exact hr.toSound.member H hi hu hx
  intro hx
  have hb := (H.boxed hi hx).1
  exact ⟨hb,hw.high (fun i => (hb i).1) (hr.complete _ hi _ hx)⟩


end Fan

end Attainable
end
