module

public import RateReview.Proofs.Ledger.Rules

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

variable {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
  {τ : Attainable.Row}

variable {R : Menu d} {b : Events d} {p : Page}

variable {D : R.Solver} {u : ℕ → Option (Plan.Cmd D)} {v : ℕ → Plan.Cmd D}
    {B : Amount} {X : Kind}

structure Validated (M : Meter I A) (P : Meter J C) (D : R.Solver) (τ : Attainable.Row)
    (u : ℕ → Option (Plan.Cmd D)) : Prop where
  obeys : Branch.Obeys (Plan.law D) u
  safe : ∃ δ, Wire.Gap τ δ ∧ (controller D M P).Pass 0 u δ

structure Witness (M : Meter I A) (P : Meter J C) (D : R.Solver) (τ : Attainable.Row)
    (X : Kind) (x : Vec d) (u : ℕ → Option (Plan.Cmd D)) (B : Amount) : Prop
    extends Validated M P D τ u where
  rates : Cap (transmit D u) x B
  effective : X = .C ∨ X = .D → Regular u
  modulus : X = .D → Computable B
  periodic : X = .S → PeriodicTail u

namespace Validated

variable (hu : Validated M P D τ u)
include hu

theorem pad (h : Branch.Segment u k N v) :
    ∃ b, ∃ _W : Play R b,
      (∀ t < N, Plan.event D (v t) = b t) ∧
      (∀ t < N, transmit D u (k+1+t) = output b t) ∧
      ∃ δ, Wire.Gap τ δ ∧ Through M P (Offer.actions R b) δ N := by
  obtain ⟨b,⟨W⟩,he⟩ := Plan.pad (hu.obeys.2 k N v h)
  obtain ⟨δ,hd,hp⟩ := hu.safe
  refine ⟨b,W,fun t ht => (he _ ht).1,?_,δ,hd,(segment_safe h hp).congr ?_⟩
  · intro t ht
    rw [transmit,show k+1+t = k+(t+1) by omega,h.2 _ ht,Option.bind_some]
    exact (he _ ht).2.1
  intro t ht
  rw [Function.comp_apply,now,(he _ ht).1,(he _ ht).2.2]; rfl

theorem segment (hs : Space β K) (hr : Rules M P R τ β K)
    (h : Branch.Segment u k N v) :
    Credit K N (bill (transmit D u) (k+1) N) 0 := by
  obtain ⟨b,W,_,he,δ,hd,hp⟩ := hu.pad h
  have hb : bill (transmit D u) (k+1) N = bill (output b) 0 N := by
    funext i
    exact block_eq fun t ht => by rw [charge,he t ht,charge,zero_add]
  rw [hb]
  exact Rules.paid_up hs hr W hp hd

theorem block (hs : Space β K) (hr : Rules M P R τ β K)
    (h : Branch.Segment u k N v) :
    Credit K (1+N) (bill (transmit D u) k (1+N)) (1-(β:ℝ)) := by
  have hc : Credit K 1 (bill (transmit D u) k 1) (1-(β:ℝ)) := by
    refine ⟨_,hs.contains,fun i => ?_⟩
    simp [bill,transmit,charge,h.1,ceiling]
  exact join hs.convex hc (hu.segment hs hr h) (by linarith)

end Validated

end Ledger

end Attainable
end
