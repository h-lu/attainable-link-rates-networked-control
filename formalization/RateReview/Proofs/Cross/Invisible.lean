module

public import RateReview.Proofs.Cross.Private

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d h : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

namespace Reports
variable (H : Reports F W s tag read)
include H

theorem locked (hq : Quiet F W s tag d t) (hp : ∀ i ≤ t, Private F W s d i)
    (h : Before d r) : pulses F W s tag r t = base F W s tag t :=
  mixed (F := F) (t := t) (f := fun b r => tag (act F W s r t b))
    (fun u _ => (H.same u t true).symm) (fun _ _ _ hu hv he =>
      congrArg tag (private_action H.legal hq hp hu hv he)) h (fun _ _ => rfl)

theorem required (hd : d ≤ t) (hq : Quiet F W s tag d t)
    (hp : ∀ i < t, Private F W s d i) (h : Before d r)
    (he : due (base F W s tag t) b = 2) : read (act F W s r t b) = raw F r t b := by
  apply H.report
  cases t with
  | zero => rw [(H.time _).first]; rfl
  | succ t =>
    have hs := (H.time r).step t
    rw [H.locked (d := d) (fun i hi hj => hq i hi (by omega))
      (fun i hi => hp i (by omega)) h] at hs
    exact debt _ _ _ (hq _ hd le_rfl).1 ((H.time (blank g)).step _) hs _ he

theorem private_msg (hq : Quiet F W s tag d t) : Private F W s d t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hp (i) (hi : i < t) : Private F W s d i :=
      ih i hi fun j hj hu => hq j hj (hu.trans hi.le)
    intro r r' h h' b hb
    rcases lt_or_ge t d with hd|hd
    · exact before_packet h h' hd
    by_cases he : due (base F W s tag t) b = 2
    · let v := switch F r t b
      have hv : Before d v := fun i hi => (unchanged (hi.trans_le hd)).trans (h _ hi)
      have ha := H.required hd hq hp h he
      have ha' := H.required hd hq hp h' he
      have hu := H.required hd hq hp hv he
      have hn : raw F r t b ≠ raw F v t b := by
        unfold v; rw [switched]; cases raw F r t b <;> decide
      apply Fan.third (Fan.range W H.legal _ _ _) (Fan.range W H.legal _ _ _)
        (Fan.range W H.legal v t (F.port b))
      · intro hc
        have hs := matching H.legal hq hp h hv (b := b)
          (fun i hi => by unfold v raw; rw [unchanged hi]) hc
        exact hn (ha.symm.trans ((congrArg read hs).trans hu))
      intro hc
      have hs := matching H.legal hq hp h' hv (b := b)
        (fun i hi => (hb _ hi.le).symm.trans (by unfold v raw; rw [unchanged hi])) hc
      exact hn ((hb _ le_rfl).trans (ha'.symm.trans ((congrArg read hs).trans hu)))
    apply single H.legal
    rw [(hq t hd le_rfl).2,price]
    have hh : 1 ≤ due (base F W s tag t) b ∧ due (base F W s tag t) b ≤ 2 :=
      Realize.bound _ _
    omega

theorem action (hq : Quiet F W s tag d t)
    (h : Before d r) (h' : Before d r') (hh : Agree F b r r' t) :
    act F W s r t b = act F W s r' t b :=
  private_action H.legal hq (fun _ hi => H.private_msg fun _ hj hu =>
    hq _ hj (hu.trans hi)) h h' hh

theorem fixed (hq : Quiet F W s tag d t) (h : Before d r) :
    pulses F W s tag r t = base F W s tag t :=
  H.locked hq (fun _ hi => H.private_msg fun _ hj hu => hq _ hj (hu.trans hi)) h

end Reports

end Cross

end Attainable
end
