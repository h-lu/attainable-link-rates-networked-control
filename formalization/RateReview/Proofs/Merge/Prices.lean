module

public import RateReview.Proofs.Merge.Network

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


abbrev screenOf {S A : Type} {E : Screen S} (_D : Law S A E) := E
abbrev board (T : R.Solver) := screenOf (Scroll.Plan.law T)
abbrev LoadOf (F : Join g) (C : Clock) (T : R.Solver) :=
  Load F C (board T) (Scroll.Plan.Cmd T)

abbrev PlantOf (L : LoadOf F C T) (M : Speed.Meter I A) (P : Speed.Meter J B) (p : Plant) :=
  Model L (Scroll.Plan.law T) (controller T M P) 0 p

structure Market (β : ℚ) (L : LoadOf F C T) (M : Speed.Meter I A) (P : Speed.Meter J B)
    (p : Plant) (j : Pricing d) : Prop where
  positive : 0 < d
  time : Nonempty (Frame.Space C β)
  law : PlantOf L M P p
  distinct : Distinguished p j
  tariff : ∀ y i, L.ask y (law.toChannel.link (selected distinct i)) =
    Realize.alphabet i (y.bind (Scroll.Plan.shows T))

variable {L : LoadOf F C T}

namespace Market
variable (W : Market β L M P p j)
include W

theorem binary : BinaryDesign p j := ⟨W.law.valid,W.law.common,W.distinct⟩

abbrev word (W : Market β L M P p j) (s : Protocol p) := trace W.law.toChannel F s

theorem lower (hs : Safe p τ s) (i t) :
    charge (Frame.bill (Scroll.Plan.shows T) (W.word s)) i t ≤
      cost s (selected W.distinct i) t := by
  let e := selected W.distinct i
  have hh := bound W.law.toChannel (works W.law hs) hs.legal (W.law.toChannel.link e) t
  rw [Equiv.symm_apply_apply] at hh
  rw [charge,← Realize.bits]
  apply Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (Realize.bound _ _).1)
  apply Nat.cast_le.mpr
  exact (W.tariff (W.word s t).bill i).symm.le.trans hh

theorem low (hx : x ∈ subpeak d β) (hh : scaled C x ∈ pricedRegion p j τ X) :
    ∃ u B, Witness M P T τ X x u B := by
  obtain ⟨s,hs⟩ := hh
  obtain ⟨hs'⟩ := W.time
  have hv := obeys_time _ (works W.law hs.1)
  obtain ⟨hl,u,he,B,hB,hc⟩ := Frame.low hs' W.positive hx hv
    (Realize.from_windows W.distinct hs (W.lower hs.1))
  obtain ⟨hz,hp,hr,hf⟩ := necessary W.law (suitable T M P) hs.1 hl he
  refine ⟨u,B,⟨hz,hp⟩,hB,fun h => hr (Realize.algorithm hs.2.2 h),hc,?_⟩
  rintro rfl; exact hf hs.2.2

theorem prices (v : ℕ → Scroll.Plan.Cmd T) (i t) :
    cost (L.protocol (Scroll.Plan.law T) v W.law.toChannel) (selected W.distinct i) t =
      charge (Frame.bill (Scroll.Plan.shows T) (stream C v)) i t := by
  rw [charge,← Realize.bits]
  exact congrArg (fun n : ℕ => Real.logb 2 n) (W.tariff (stream C v t).bill i)

theorem high (hx : 0 ≤ x) (hh : Presents M P R τ X x) :
    scaled C x ∈ pricedRegion p j τ X := by
  obtain ⟨v,hv,hp,hc,hf,ha⟩ := hh.run hx T
  have hs := safe W.law (suitable T M P) hv hp
  have hl : 0 ≤ scaled C x := fun i => by
    have : 0 ≤ x i := hx i
    change (0:ℝ) ≤ paid C (x i)
    unfold paid; positivity
  exact Realize.priced W.distinct W.law.common hs hl (W.prices v)
    (fun h => algorithm W.law hv (hc h)) (fun h => finite W.law hv (hf h))
    (Frame.high (o := Scroll.Plan.shows T) C hx ha)

theorem plain (h : C.extra = 0) : Fan.Exact β M P T p j := by
  refine ⟨W.binary,fun hx hh => W.low hx (by rw [Frame.plain h]; exact hh),fun hx hh => ?_⟩
  simpa only [Frame.plain h] using W.high hx hh

end Market

end Merge

end Attainable
end
