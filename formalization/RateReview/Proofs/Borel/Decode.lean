module

public import RateReview.Proofs.Borel.Events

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

theorem never_done {y : ℝ} {j k : ℕ} {a : ℕ → ℕ}
    (hy : y < 1/2)
    (h : Line.Finished (convert N) trivialMeter (Index.table b) .base (split y) j a k) : False := by
  have hp := h.part
  unfold Offerings.select at hp
  split at hp
  · exact Bool.false_ne_true hp.done
  have hq : Line.Outcome (convert N) trivialMeter (Index.menu b) .base .A
      (split y) j.unpair.2 a := .inl ⟨k,hp⟩
  exact hy.not_ge ((Index.outcome hq) ▸ (Index.above _).le)

include W he

theorem extract (hm : Measurable M) (ht : ∀ x, t x ∈ segment) (hl : ∀ x, t x < 1/2)
    (hs : ∀ x, Choosable p 1 (t x) (M x)) :
    ∃ j a, Read j ∧ Reads a ∧ ∀ x, Line.Admits (j x) (a x) ∧ Line.price (j x) (a x) = t x := by
  obtain ⟨u,hu,hb⟩ := witness W he hm ht hs
  choose B h using hb
  have hr := Index.check N b .base
  have ho := fun x => (Line.boundary (ht x)).2
  have hi (x) : split (t x) 0 < 1 :=
    (Line.subpeak_of_box (Line.inside (ht x)) 0).2.trans Line.space.room
  have rep (x) := (h x).toValidated.repeated Line.space hr (h x).rates (ho x)
  cases isEmpty_or_nonempty α with
  | inl hα => exact ⟨_,_,Read.const 0,fun _ => Read.const 0,fun x => isEmptyElim x⟩
  | inr hα =>
    obtain ⟨w₀,_⟩ := rep (Classical.choice hα)
    let : Nonempty (Scroll.Plan.Cmd T) := ⟨w₀ 0⟩
    obtain ⟨w,hw,hv⟩ := repeat_path hu rep
    choose V hp using fun x => (h x).path (hv x) (hi x)
    have hall (x) : ∀ k, (V x).E k := by
      rcases (hp x).limits (hi x) with ⟨k,hk,_,hd⟩|⟨hh,_⟩
      · exact (never_done (N := N) (b := b) (j := (V x).j) (a := (V x).a) (k := k)
          (hl x) ⟨(V x).accepted hk,(hp x).valid k hk,(hp x).terminal Line.space hr
            (ho x) hk hd,(hp x).paid k hk,hd⟩).elim
      exact hh
    have hn : Reads (fun x => Scroll.Plan.event T ∘ w x) :=
      fun i => (hw i).map (Scroll.Plan.event T)
    obtain ⟨hj,ha⟩ := pages hn V hall
    exact ⟨_,_,hj.map (fun j => j.unpair.2),ha,fun x =>
      Index.chosen_left (Line.outcome (h x) hr (ho x) (hi x) (hv x) (hp x)) (hl x)⟩

theorem no_calendar :
    ¬ ∃ f : selectorInterval → Calendar p, Measurable f ∧
      ∀ t, Choosable p 1 t.val (f t) := by
  rintro ⟨f,hf,h⟩
  let g := fun z => (⟨chooseAt z,coord_mem (pad z)⟩ : selectorInterval)
  have hg : Continuous g := continuous_choice.subtype_mk _
  have ht (z) : chooseAt z ∈ segment :=
    ⟨by linarith [(g z).property.1],by linarith [(g z).property.2]⟩
  have hl (z) : chooseAt z < 1/2 := by linarith [(g z).property.2]
  obtain ⟨j,a,hj,_,ha⟩ := extract W he (hf.comp hg.measurable) ht hl (fun z => h (g z))
  exact no_choice (hj.map Line.answer).measurable (fun z => Line.choice (ha z).1 (ha z).2)

theorem decoder (a : Bits) :
    ∃ decode : DecodingDomain p (embed a) → (ℕ → ℕ), Measurable decode ∧
      ∀ w, Has a w.val.1 (decode w) := by
  let t := fun w : DecodingDomain p (embed a) => embed a w.val.1
  have hm : Measurable fun w : DecodingDomain p (embed a) => w.val.2 :=
    measurable_snd.comp measurable_subtype_coe
  obtain ⟨j,y,_,hy,hh⟩ := extract W he hm (t := t)
    (fun w => Line.image_segment _ _) (fun w => by
      dsimp only [t]; linarith [(embed_mem a w.val.1).2]) (fun w => w.property)
  have hr : Reads (fun w => Line.replies (y w)) := fun i => (hy i).map Line.output
  exact ⟨_,hr.measurable,fun w => Line.decode (hh w).1 (hh w).2⟩

end Borel

end Attainable
end
