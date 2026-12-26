module

public import RateReview.Proofs.Fan.Answers

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

variable {g : Net} {S A : Type} {E : Screen S} {n : ℕ} {p : Plant}

variable {F : Fork g} {L : Load F A} {D : Law S A E} [Fintype A]
  {H I : Type} [Fintype I] {C : Program (Option A) H I}
  {τ : Attainable.Row} {s : Protocol p}

/-- A shared source with two full outgoing binary links. -/
structure Realization {g : Net} {F : Fork g} {A : Type} [Fintype A] 
    (L : Load F A) {S : Type} {E : Screen S} (D : Law S A E)
    {H I : Type} [Fintype I] (C : Program (Option A) H I) (n : ℕ) (p : Plant) :
    Prop extends Channel g (Link g) (U g A E 2) 2 p where
  low : ∀ {s τ}, Safe p τ s →
    ∃ z : ℕ → Call A, Obeys D (fun t => (z t).1) ∧
      (∃ d, Gap τ d ∧ C.Pass n (fun t => (z t).1) d) ∧
      (∀ e t, L.size (z t) e ≤ s.clock (toChannel.link.symm e) t) ∧
      (Algorithmic s → Regular z) ∧ (FiniteState s → PeriodicTail z)
  high : ∀ {τ f d}, D.Plays f → Gap τ d → C.Clears (launch f) →
    C.Pass n (launch f) d → ∃ s, Safe p τ s ∧
      (∀ e t, s.clock e t = L.size (schedule (launch f) t) (toChannel.link e)) ∧
      (Regular f → Algorithmic s) ∧
      (PeriodicTail (fun t => (f t,D.state f t)) → FiniteState s)

theorem realizes (W : Implements (watch L D).watch (extend C) F.key 2 n p) :
    Realization L D C n p := by
  let w := W.toChannel
  refine ⟨w,?_,?_⟩
  · rintro s τ ⟨ρ,hr,hl,hs⟩
    have hw (r i) := (W.checked hl (hs (i+1)) hr.one_le r).1
    refine ⟨trace w F s,complies w hl hw,⟨_,gap_of_radius hr,?_⟩,
      bound_clock w hl hw,fun ha => (regular_fixed w F.key ha).map Act.z,
      fun hf => period_map (periodic_fixed w F.key hf) Act.z⟩
    intro h t
    let r : Inputs g (Link g) := fun _ _ _ => false
    have hb := (W.checked hl (hs (t+1)) hr.one_le r).2 h
    rw [extended] at hb
    simp only [trace_eq] at hb
    exact hb
  · intro τ f d hf hd hc hp
    let ff := Plan.feed D f
    let s := L.protocol D f w
    refine ⟨s,?_,fun _ _ => rfl,fun h =>
      (L.scheme E).algorithm w ff (Plan.computed D f hf h),fun h =>
      (L.scheme E).finite w ff (Plan.bounded D f hf h)⟩
    apply W.secure ((L.scheme E).legal w ff) hd (fun r => L.lawful D f w r hf)
    · intro r b
      change (C (w.moves (L.protocol D f w) r 0 F.key).z.1 b).Clears
      rw [Load.signal]
      exact hc b
    · intro r h t
      rw [extended]
      change C.high n (fun i => (w.moves (L.protocol D f w) r i F.key).z.1) h (t+1) none ≤ _
      simp only [Load.signal]
      exact hp h t

theorem compile [Fintype H] [Nonempty H] {shape : Plant → Prop}
    (ha : Geometry.Available shape) (L : Load F A) (D : Law S A E) (C : Program (Option A) H I) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, shape (p n) ∧ Realization L D C n (p n) := by
  obtain ⟨p,hp,h⟩ := assemble ha F.hg (watch L D).watch (extend C) F.key (le_refl 2)
  exact ⟨p,hp,fun n => ⟨(h n).1,realizes (h n).2⟩⟩


end Fan

end Attainable
end
