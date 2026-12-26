module

public import RateReview.Proofs.Merge.Answer
public import RateReview.Proofs.Wire.Uniform

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}

variable {H I : Type} [Fintype I] [Fintype A] {P : Storage.Program (Option A) H I}
    {τ : Attainable.Row} {δ : ℝ}

open Storage

def machine (g : Net) (C : Clock) (P : Program (Option A) H I) :
    Program (Label g C A) H I := fun a => delay C P a.z

omit [Fintype A] in
theorem machine_high (P : Program (Option A) H I) (x : ℕ → Label g C A) (n h t) :
    (machine g C P).high n x h t = (delay C P).high n (fun i => (x i).z) h t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Program.high,Program.high,ih]; rfl

abbrev Model (L : Load F C E A) (D : Law S A E) (P : Program (Option A) H I)
    (n : ℕ) (p : Plant) := Uniform (watch L D).watch (machine g C P) F.key 2 n p

theorem compile [Fintype H] [Nonempty H] {shape : Plant → Prop}
    (ha : Geometry.Available shape) (L : Load F C E A)
    (D : Law S A E) (P : Program (Option A) H I) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, shape (p n) ∧ Model L D P n (p n) :=
  Wire.uniform ha F.hg (watch L D).watch (machine g C P) F.key (le_refl 2)

variable (W : Model L D P n p)
include W

theorem contracts : Contracts p :=
  W.contracts (by change some (depth C) ≠ none; simp)

theorem forgets (hs : Sleeps P) : Forgets p := by
  apply W.forgets (by change some (depth C) ≠ none; simp)
  intro a h
  rw [machine,delay_idle hs]
  exact Step.clears_off

theorem works (hs : Safe p τ s) : Works W.toChannel L D s := by
  obtain ⟨ρ,hr,hl,hs⟩ := hs
  exact fun r i => (W.checked hl (hs (i+1)) hr.one_le r).1

theorem necessary (hp : Suitable P) (hs : Safe p τ s)
    (hl : Live (trace W.toChannel F s)) {u} (he : Emits (trace W.toChannel F s) u) :
    Branch.Obeys D u ∧ (∃ δ, Gap τ δ ∧ P.Pass n u δ) ∧
      (Algorithmic s → Regular u) ∧ (FiniteState s → PeriodicTail u) := by
  have hw := works W hs
  refine ⟨obeys _ hw hs.legal hl he,?_,fun h =>
    Frame.regular hl he ((regular_fixed _ F.key h).map Label.z),fun h =>
    Frame.periodic hl he (period_map (periodic_fixed _ F.key h) Label.z)⟩
  obtain ⟨ρ,hr,hy,hρ⟩ := hs
  exact ⟨_,gap_of_radius hr,extract hp (obeys_time _ hw) he hl (gap_of_radius hr).1
    (fun h t => by
      have hh := (W.checked hy (hρ (t+1)) hr.one_le (blank g)).2 h
      rw [machine_high] at hh
      simp only [key] at hh
      exact hh)⟩

theorem clears (f : ℕ → A) (r) :
    (machine g C P).Clears (fun i => L.run D f r W.toChannel i F.key) := by
  intro h
  change (delay C P (L.run D f r W.toChannel 0 F.key).z h).Clears
  rw [L.sync D f r W.toChannel]
  exact clear P (Frame.valid C f) h

theorem pass (hp : Suitable P) (hs : P.Pass n (Branch.launch f) (Offer.margin τ)) (r) :
    (machine g C P).Pass n (fun i => L.run D f r W.toChannel i F.key) (Offer.margin τ) := by
  intro h t
  rw [machine_high]
  have hh : (fun i => (L.run D f r W.toChannel i F.key).z) = stream C f :=
    funext fun i => L.sync D f r W.toChannel i _
  rw [hh]
  exact Frame.insert hp (Frame.valid C f) (emit C f) (live_stream C f) hs h t

theorem safe (hp : Suitable P) (hf : D.Plays f) (hs : P.Pass n (Branch.launch f) (Offer.margin τ)) :
    Safe p τ (L.protocol D f W.toChannel) :=
  W.secure (L.scheme.legal ..) (Offer.gap τ) (fun r => L.lawful D f r W.toChannel hf)
    (clears W f) (pass W hp hs)

theorem radius (hp : Suitable P) :
    ∃ ρ, 1 < ρ ∧ ∀ f, D.Plays f → P.Pass n (Branch.launch f) 1 →
      SafeAt p (L.protocol D f W.toChannel) ρ := by
  obtain ⟨ρ,hρ,h⟩ := W.fixed_radius
  exact ⟨ρ,hρ,fun f hf hs => h _ (L.scheme.legal ..) (fun r => L.lawful D f r W.toChannel hf)
    (clears W f) (pass W (τ := .reserve) hp hs)⟩

theorem algorithm (hf : D.Plays f) (hr : Regular f) :
    Algorithmic (L.protocol D f W.toChannel) :=
  L.scheme.algorithm _ _ (computed C hf hr)

theorem finite (hf : D.Plays f) (hr : PeriodicTail (fun t => (f t,D.state f t))) :
    FiniteState (L.protocol D f W.toChannel) :=
  L.scheme.finite _ _ (bounded C hf hr)

end Merge

end Attainable
end
