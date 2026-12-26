module

public import RateReview.Proofs.Branch.Clock
public import RateReview.Proofs.Wire.Assembly

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

variable {T : Tree g} {L : Plan T A P} {D : Law S A E} [Fintype A]
  {H I : Type} [Fintype I] {C : Program (Option A) H I}
  {τ : Attainable.Row} {s : Protocol p}

/-- Safety and communication estimates for the four extra query links.
The observable word also specifies the guard choice on every tick. -/
structure Realization {g : Net} {T : Tree g} {A : Type} [Fintype A] {P : ℕ}
    (L : Plan T A P) {S : Type} {E : Screen S} (D : Law S A E)
    {H I : Type} [Fintype I] (C : Program (Option A) H I) (n : ℕ) (p : Plant) :
    Prop extends Channel g (K P) (U g A E P) P p where
  depth : rat p.depth = 1
  contracts : Contracts p
  measured : Measured p
  forgets : (∀ a b, (C a b).Clears) → Forgets p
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

theorem realizes (W : Implements (L.test D).watch (extend C) T.key P n p) :
    Realization L D C n p := by
  let w := W.toChannel
  refine ⟨w,W.depth,W.contracts (by change some 1 ≠ (none : Option ℕ); decide),W.measured,
    fun h => W.forgets (by change some 1 ≠ (none : Option ℕ); decide) (fun _ b => h _ b),?_,?_⟩
  · rintro s τ ⟨ρ,hr,hl,hs⟩
    have hw (r i) := (W.checked hl (hs (i+1)) hr.one_le r).1
    refine ⟨Plan.trace w T s,Plan.complies w hw,⟨_,gap_of_radius hr,?_⟩,
      Plan.bound_clock w hl hw,fun ha => (regular_fixed w T.key ha).map Act.z,
      fun hf => period_map (periodic_fixed w T.key hf) Act.z⟩
    intro h t
    let r : Inputs g (K P) := fun _ _ _ => false
    have hb := (W.checked hl (hs (t+1)) hr.one_le r).2 h
    rw [extended] at hb
    simp only [Plan.trace_eq] at hb
    exact hb
  · intro τ f d hf hd hc hp
    let F := Plan.feed D f
    let s := L.protocol D f w
    refine ⟨s,?_,fun _ _ => rfl,fun h =>
      (L.scheme E).algorithm w F (Plan.computed D f hf h),fun h =>
      (L.scheme E).finite w F (Plan.bounded D f hf h)⟩
    apply W.secure ((L.scheme E).legal w F) hd (fun r => L.lawful D f w r hf)
    · intro r b
      change (C (w.moves (L.protocol D f w) r 0 T.key).z.1 b).Clears
      rw [Plan.signal]
      exact hc b
    · intro r h t
      rw [extended]
      change C.high n (fun i => (w.moves (L.protocol D f w) r i T.key).z.1) h (t+1) none ≤ _
      simp only [Plan.signal]
      exact hp h t

theorem compile [Fintype H] [Nonempty H] {shape : Plant → Prop}
    (ha : Geometry.Available shape) (L : Plan T A P) (D : Law S A E) (C : Program (Option A) H I) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, shape (p n) ∧ Realization L D C n (p n) := by
  obtain ⟨p,hp,h⟩ := assemble ha T.hg (L.test D).watch (extend C) T.key L.high
  exact ⟨p,hp,fun n => ⟨(h n).1,realizes (h n).2⟩⟩

end Branch

end Attainable
end
