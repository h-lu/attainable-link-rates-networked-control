module

public import RateReview.Proofs.Ledger.Marker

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

def Marked (D : R.Solver) (u : ℕ → Option (Plan.Cmd D)) (k r N : ℕ) :=
  u r = none ∧ (∀ i < N, u (r+(i+1)) ≠ none) ∧ EndAt (Plan.event D ∘ read D u r) k N

theorem marked_iff :
    Marked D u k a N ↔ ∃ v, Branch.Segment u a N v ∧ EndAt (Plan.event D ∘ v) k N := by
  constructor
  · rintro ⟨h₀,hs,he⟩; exact ⟨_,section_of h₀ hs,he⟩
  rintro ⟨v,h,he⟩
  exact ⟨h.1,fun i hi => by rw [h.2 _ hi]; simp,
    he.congr (fun i hi => by rw [Function.comp_apply,Function.comp_apply,read,h.2 _ hi]; rfl)⟩

theorem computable_test (h : Regular u) :
    ComputablePred fun z : ℕ × ℕ × ℕ => Marked D u z.1 z.2.1 z.2.2 := by
  let f : ℕ → ℕ := fun t => flag (Plan.event D ((u t).getD (blankCmd D)))
  have hf : Computable f := h.read (fun t => flag (Plan.event D (t.getD (blankCmd D))))
  have hj := (h.comp (by fun_prop : Computable fun z : (ℕ × ℕ × ℕ) => z.2.1)).test (· = none)
  have hh := (h.comp (by fun_prop : Computable fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.2.1+(z.2+1))).test (· ≠ none)
  have hi := Slow.c_forall (P := fun z i => u (z.2.1+(i+1)) ≠ none)
    (by fun_prop : Computable fun z : (ℕ × ℕ × ℕ) => z.2.2) hh
  have hl := hf.comp (by fun_prop : Computable fun z : (ℕ × ℕ × ℕ) => z.2.1+(z.2.2-1+1))
  have hw := Slow.c_initial (f := fun z i => f (z.2.1+(i+1)))
    (by fun_prop : Computable fun z : (ℕ × ℕ × ℕ) => z.2.2)
    (hf.comp (by fun_prop))
  exact conjunction hj (conjunction hi (conjunction
    (by fun_prop : ComputablePred fun z : (ℕ × ℕ × ℕ) => 0 < z.2.2)
    (conjunction (Effective.preimage Primrec.eq.computablePred (hl.pair (.const _)))
      (Effective.preimage Primrec.eq.computablePred ((pr_sum.to_comp.comp hw).pair (by fun_prop))))))

def sample (D : R.Solver) (u : ℕ → Option (Plan.Cmd D)) (z : ℕ × ℕ) :=
  if Marked D u z.1 z.2.unpair.1 z.2.unpair.2 then z.2.unpair.2 else 0

theorem computable_sample (h : Regular u) : Computable (sample D u) :=
  c_ite (Effective.preimage (computable_test h) (by fun_prop : Computable fun z : ℕ × ℕ => (z.1,z.2.unpair))) (by fun_prop) (.const _)

theorem Witness.bound (hu : Witness M P D τ X x u B) (hs : Space β K)
    (hr : Rules M P R τ β K) (hx : x ∉ interior K) (k) :
    ∃ m, ∀ s, sample D u (k,s) ≤ m := by
  obtain ⟨ε,hε,h₀,hh⟩ := hr.strict k
  obtain ⟨m,hm⟩ := tolerance_small hε
  refine ⟨B m*2^m,fun s => ?_⟩
  let r := s.unpair.1
  let N := s.unpair.2
  change (if Marked D u k r N then N else 0) ≤ _
  split
  · next h =>
    obtain ⟨v,hv,he⟩ := marked_iff.mp h
    obtain ⟨b,W,hb,hw,δ,hd,hp⟩ := hu.toValidated.pad hv
    obtain ⟨hk,hN⟩ := recover_end W (he.congr hb)
    have hc := Rules.gain hs W hp hd hN hk h₀ hh
    have hz : bill (output b) 0 N = bill (transmit D u) (r+1) N := by
      funext i
      exact block_eq (fun t ht => by rw [charge,zero_add,charge,hw t ht])
    rw [hz] at hc
    exact short hs hu.rates hx hc hm
  omega

def Dominated (a : ℕ → ℕ) :=
  ∃ g : ℕ × ℕ → ℕ, Computable g ∧ (∀ k, ∃ m, ∀ s, g (k,s) ≤ m) ∧
    ∀ k, ∃ s, a k ≤ g (k,s)

theorem Witness.dominated (hu : Witness M P D τ X x u B) (hs : Space β K)
    (hr : Rules M P R τ β K) (hx : x ∉ interior K) (he : Regular u)
    (hv : Repeats u v) (W : Play R (Plan.event D ∘ v)) (hk : ∀ k, W.E k) :
    Dominated W.a := by
  refine ⟨_,computable_sample he,hu.bound hs hr hx,fun k => ?_⟩
  obtain ⟨r,h⟩ := hv (W.first k)
  have hh := marked_iff.mpr ⟨v,h,end_at W (hk k)⟩
  refine ⟨Nat.pair r (W.first k),?_⟩
  simp only [sample,Nat.unpair_pair,hh,ite_true]
  exact (W.bound k).le

end Ledger

end Attainable
end
