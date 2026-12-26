module

public import RateReview.Proofs.Borel.Offers

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α : Type} [MeasurableSpace α] {b : Bool} {p : Plant} {I A : Type} [Fintype I]
    {N : Score.Machine I A (1/4)} {F : Merge.Join squareNet} {C : Frame.Clock}
    {T : (Index.table b).Solver} {D : Merge.LoadOf F C T}
    {M : α → Calendar p} {t : α → ℝ}

open Merge Offer Offerings Ledger Gauge Universal
variable (W : Market Line.β D (convert N) trivialMeter p (firstEdges 4)) (he : C.extra=C.width)

open Rhythm

theorem packed (F : Set (Bits × (ℕ → ℕ))) (a : Bits) (Q : Line.Prefix) :
    Reads (fun w : F => Q.pack (pad (weave a w.val.1)) w.val.2) := by
  have hc : Measurable fun w : F => pad (weave a w.val.1) :=
    (continuous_pad.comp continuous_weave).measurable.comp
      (measurable_const.prodMk (measurable_fst.comp measurable_subtype_coe))
  have hy : Measurable fun w : F => w.val.2 := measurable_snd.comp measurable_subtype_coe
  intro i
  exact ((Reads.of_measurable hc i).pair (Reads.of_measurable hy i)).map fun z =>
    Q.pack (fun _ => z.1) (fun _ => z.2) i

def Fixed (r : ℝ) := ∀ v, (Plan.law T).Plays v →
  (controller T (convert N) trivialMeter).Pass 0 (Branch.launch v) 1 →
  SafeAt p (D.protocol (Plan.law T) v W.law.toChannel) r

variable {r : ℝ} (hr : Fixed W r)
include W he hr

theorem install {y : ℝ} (hy : 0 ≤ split y) {v : ℕ → Plan.Cmd T}
    (hv : (Plan.law T).Plays v)
    (hp : (controller T (convert N) trivialMeter).Pass 0 (Branch.launch v) 1)
    (ha : Achieves .A (transmit T (Branch.launch v)) (split y)) :
    AtSplit p r y (D.protocol (Plan.law T) v W.law.toChannel) := by
  have hs := hr v hv hp
  refine ⟨hs,?_⟩
  unfold allocation
  rw [← Frame.double he]
  obtain ⟨B,hB,_⟩ := Frame.high (o := Plan.shows T) C hy ha
  apply meets_of_modulus hs.1 _ (Realize.to_windows W.distinct W.law.common hs.1 (W.prices v) hB)
  intro e
  unfold fill
  split
  · next h =>
      have : (0:ℝ) ≤ split y (Classical.choose h) := hy _
      change (0:ℝ) ≤ Frame.paid C (split y (Classical.choose h))
      unfold Frame.paid; positivity
  exact zero_le_one

theorem selectable : NoSelection p r := by
  refine ⟨fun y hy => ?_,no_calendar W he⟩
  obtain ⟨j,x,hx,hp⟩ := Line.feasible hy
  subst y
  have h := ((Line.universal_offer (convert N) trivialMeter .reserve hx).left
    (Index.menu b)).presents
  have hn := Line.nonneg (Line.small j x)
  obtain ⟨v,hv,hp,_,_,ha⟩ := h.run hn T
  exact ⟨_,install W he hr hn hv hp ha⟩

theorem universal : UniversalSelection p r := by
  intro S hS
  obtain ⟨a,ha⟩ := closed_code hS
  refine ⟨embed a,continuous_embed_left a,fun _ _ h => (Universal.injective h).2,embed_mem a,?_,?_⟩
  · obtain ⟨Q⟩ := Line.prefix_exists
    let x := fun w : S => Q.pack (pad (weave a w.val.1)) w.val.2
    have hh (w : S) : Line.Offers (convert N) trivialMeter (Index.table b) .reserve .A
        (split (embed a w.val.1)) (Nat.pair 0 0) (x w) := by
      obtain ⟨h₀,h₁⟩ := Line.encode Q ((ha _ _).mpr w.property)
      rw [← h₁]
      exact (Line.universal_offer _ _ _ h₀).left _
    have hn := fun w : S => Line.nonneg (Line.image_segment a w.val.1)
    obtain ⟨v,hv,h⟩ := issue T (packed S a Q) hn hh
    refine ⟨_,protocol D (Plan.law T) W.law.toChannel hv,fun w => ?_⟩
    exact install W he hr (hn w) (h w).1 (h w).2.1 (h w).2.2
  obtain ⟨f,hf,hw⟩ := decoder W he a
  exact ⟨f,hf,fun w => (ha _ _).mp (hw w)⟩

end Borel

end Attainable
end
