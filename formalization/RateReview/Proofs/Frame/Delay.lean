module

public import RateReview.Proofs.Frame.Weights

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}

open Storage

variable {H I : Type} [Fintype I] {P : Program (Option A) H I} {δ : ℝ}
    {X Y : Storage.Vector I} {q q' : Tick C A} {h g : ℕ → H}


structure Suitable (P : Program (Option A) H I) : Prop where
  reset : ∀ h, P none h = .off
  simple : ∀ a h, Simple (P a h)

def Sleeps (P : Program (Option A) H I) := ∀ a h, P a h = .off

def delay (C : Clock) (P : Program (Option A) H I) : Program (Tick C A) H I :=
  fun q h => if q.close then P q.prev h else
    if q.prev = none ∨ Sleeps P then .off else .pause

theorem delay_idle (hp : Sleeps P) (q : Tick C A) (h) : delay C P q h = .off := by
  rw [delay,ite_eq_left (Or.inr hp : q.prev=none ∨ Sleeps P),hp,ite_self]

theorem clear (P : Program (Option A) H I) (hv : Valid z) : (delay C P).Clears z := by
  intro h
  rw [hv.first,delay,Tick.start,Tick.close,ite_eq_right (not_false),Tick.prev,
    ite_eq_left (.inl rfl)]
  exact Step.clears_off

theorem keep (hf : Follows q q') (hh : ¬q.close) (hn : q'.prev ≠ none) :
    q.prev ≠ none := by
  cases q <;> cases q' <;> simp only [Follows,Tick.close,Tick.prev] at *
  all_goals grind

def Aligned (z : ℕ → Tick C A) (h g : ℕ → H) :=
  ∀ t, (z t).close → h t = g (count z t)

def Match (P : Program (Option A) H I) (q : Tick C A) (X Y : Storage.Vector I) :=
  q.prev ≠ none → ¬ Sleeps P → Similar X Y

variable (hp : Suitable P) (hv : Valid z) (he : Emits z u) (ha : Aligned z h g)

include hp hv he ha

omit hv in
theorem compare_at (n t) (hm : Match P (z t) ((delay C P).high n z h t)
    (P.high n u g (count z t))) (hc : (z t).close) :
    Compares ((delay C P).high n z h (t+1)) (P.high n u g (count z t+1)) := by
  rw [Program.high,Program.high,delay,ite_eq_left hc,he _ hc,ha _ hc]
  by_cases hh : (z t).prev=none
  · rw [hh,hp.reset]; exact same_off ..
  by_cases hi : Sleeps P
  · rw [hi]; exact same_off ..
  exact compare (hm hh hi) (hp.simple ..) _

theorem matched (n t) : Match P (z t) ((delay C P).high n z h t)
    (P.high n u g (count z t)) := by
  induction t with
  | zero => rw [hv.first]; exact fun h => (h rfl).elim
  | succ t ih =>
    intro hn hi
    rw [count]
    split
    · next hc => exact (compare_at hp he ha n t ih hc).1
    next hc =>
      have hh := keep (hv.step t) hc hn
      rw [Nat.add_zero,Program.high,delay,ite_eq_right hc,ite_eq_right (not_or.mpr ⟨hh,hi⟩)]
      exact pause (ih hh hi) _

theorem compare_close (n t) (hc : (z t).close) :
    Compares ((delay C P).high n z h (t+1)) (P.high n u g (count z t+1)) :=
  compare_at hp he ha n t (matched hp hv he ha n t) hc

omit ha in
theorem extract (hl : Live z) (hd : 0 ≤ δ) (hs : (delay C P).Pass n z δ) :
    P.Pass n u δ := by
  intro g i
  obtain ⟨t,ht,rfl⟩ := at_count hl i
  let h t := g (count z t)
  have ha : Aligned z h g := fun _ _ => rfl
  exact (compare_close hp hv he ha n t ht).2.1 δ hd (hs h t)

omit ha in
theorem insert (hl : Live z) {τ : Attainable.Row} (hs : P.Pass n u (Offer.margin τ)) :
    (delay C P).Pass n z (Offer.margin τ) := by
  intro h t
  by_cases ht : (z t).close
  · choose f hf hf' using at_count hl
    let g k := h (f k)
    have ha : Aligned z h g := by
      intro i hi
      unfold g
      rw [index_unique (hf _) hi (hf' _)]
    exact (compare_close hp hv he ha n t ht).2.2 τ (hs g _)
  rw [Program.high,delay,ite_eq_right ht]
  split <;> simp only [Step.high_off,Step.high_pause,pair] <;> linarith [(Offer.gap τ).2.1]

omit hp hv he ha

theorem live_stream (C : Clock) (f : ℕ → A) : Live (stream C f) :=
  fun i => ⟨base C i,(at_base C f i).ge⟩

variable {d : ℕ} {R : Offer.Menu d} {J B : Type} [Fintype J]

theorem suitable (T : R.Solver) (M : Speed.Meter I A) (L : Speed.Meter J B) :
    Suitable (Offer.controller T M L) := by
  refine ⟨fun _ => rfl,fun a h => ?_⟩
  rw [Offer.controller]
  generalize (a.map (Offer.now T)).getD Gauge.Op.off = b
  cases b <;> rcases h with ((_ | x)|(_ | y)) <;>
    simp [Gauge.program,Simple,Step.pause,Step.boundary,Step.off,Gauge.pushL,Gauge.pushR]

theorem sleeps (h : R.en = false) (T : R.Solver) (M : Speed.Meter I A) (L : Speed.Meter J B) :
    Sleeps (Offer.controller T M L) := by
  rintro (_|a) b
  · rfl
  have ho : Offer.now T a = .off := by simp [Offer.now,Offer.decideOp,h]
  simp only [Offer.controller,Option.map_some,ho,Option.getD_some,Gauge.program]

end Frame

end Attainable
end
