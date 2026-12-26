module

public import RateReview.Proofs.BurstA

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


attribute [fun_prop] Computable ComputablePred
attribute [fun_prop] Computable.comp Computable.const Computable.pair Computable.fst Computable.snd
  ComputablePred.decide ComputablePred.not Primrec.to_comp PrimrecPred.computablePred
  preimage conjunction disjunction

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

@[fun_prop] theorem c_id : Computable (fun x : α => x) := Computable.id

@[fun_prop] theorem c_apply {f : β → γ} (hf : Primrec f) {g : α → β} (hg : Computable g) :
    Computable fun a => f (g a) := hf.to_comp.comp hg

@[fun_prop] theorem c_ite {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : ComputablePred P) (hf : Computable f) (hg : Computable g) :
    Computable (fun i => if P i then f i else g i) := by
  have h : Primrec (fun t : Bool × β × β => if t.1 = true then t.2.1 else t.2.2) := by fun_prop
  exact (h.to_comp.comp (hP.decide.pair (hf.pair hg))).of_eq fun _ => by simp

theorem c_select {n : ℕ} {f : Fin n → α → ℕ} (hf : ∀ i, Computable (f i))
    {j : α → ℕ} (hj : Primrec j) :
    Computable fun a => if h : j a < n then f ⟨_,h⟩ a else 0 := by
  induction n with
  | zero => simp; exact Computable.const _
  | succ n ih =>
    have h' := ih (f := fun i => f i.castSucc) fun _ => hf _
    apply (c_ite ((Primrec.eq.comp hj (.const n)).computablePred) (hf (Fin.last n)) h').of_eq
    intro a
    split
    · next he =>
      rw [dite_eq_left (show j a < n+1 by omega)]
      congr 1
      exact Fin.ext he.symm
    next he =>
      split
      · next hl =>
        rw [dite_eq_left (show j a < n+1 by omega)]
        rfl
      rw [dite_eq_right (show ¬j a < n+1 by omega)]

variable {p : Plant} {s : Protocol p} {f : Stream}

theorem pr_asMail (p : Plant) : Primrec (asMail p) :=
  Primrec.fin_curry.mpr ((Primrec.list_getD _).comp .fst
    ((Primrec.dom_finite Fin.val).comp .snd))

theorem pr_written (p : Plant) : Primrec (written (p := p)) := by
  have h : Primrec (fun g : Mail p => List.ofFn g) :=
    Primrec.list_ofFn (f := fun e (g : Mail p) => g e) fun e => Primrec.fin_app.comp .id (.const e)
  exact Primrec.list_map .id (h.comp .snd)

theorem branch_computable (h : Algorithmic s) : Computable (branch s) := by
  have hi : Primrec (fun u : Request => u.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun u : Request => u.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun u : Request => Denumerable.ofNat (List ℕ) u.2.2) :=
    (Primrec.ofNat _).comp ht
  have h₁ : Computable fun u : Request => if hi : u.2.1 < p.links.length then
      s.clock ⟨_,hi⟩ u.2.2 else 0 :=
    c_select (j := fun u : Request => u.2.1) (f := fun e u => s.clock e u.2.2)
      (fun i => (h.1 i).comp (g := fun u : Request => u.2.2) ht.to_comp) hi
  have h₂ : Computable fun u : Request => if hi : u.2.1 < p.links.length then
      s.send ⟨_,hi⟩ (Denumerable.ofNat (List ℕ) u.2.2) else 0 :=
    c_select (j := fun u : Request => u.2.1) (f := fun e u => s.send e (Denumerable.ofNat (List ℕ) u.2.2))
      (fun i => (h.2.1 i).comp (g := fun u : Request => Denumerable.ofNat (List ℕ) u.2.2) hd.to_comp) hi
  have ha : Primrec (fun u : Request =>
      (Denumerable.ofNat ReadHistory u.2.2).map (asMail p)) :=
    Primrec.list_map ((Primrec.ofNat ReadHistory).comp ht) ((pr_asMail p).comp .snd)
  have h₃ : Computable fun u : Request => if hi : u.2.1 < p.nodes.length then
      s.act ⟨_,hi⟩ ((Denumerable.ofNat ReadHistory u.2.2).map (asMail p)) else 0 :=
    c_select (j := fun u : Request => u.2.1) (f := fun v u => s.act v ((Denumerable.ofNat ReadHistory u.2.2).map (asMail p)))
      (fun i => (h.2.2 i).comp (g := fun u : Request =>
        (Denumerable.ofNat ReadHistory u.2.2).map (asMail p)) ha.to_comp) hi
  have hz (a : ℕ) : ComputablePred (fun u : Request => u.1 = a) :=
    (Primrec.eq.comp .fst (.const a)).computablePred
  exact c_ite (hz 0) h₁ (c_ite (hz 1) h₂ h₃)

theorem serial_computable (h : Algorithmic s) : Computable (serial s) :=
  pr_min.to_comp.comp ((Computable.const _).pair ((branch_computable h).comp (.ofNat _)))

theorem coded_computable (p : Plant) (h : Computable f) : Algorithmic (coded p f) := by
  refine ⟨fun e => ?_,fun e => ?_,fun v => ?_⟩
  · exact pr_clip.to_comp.comp ((Computable.const _).pair
      (h.comp (pr_timeKey.comp ((Primrec.const _).pair .id)).to_comp))
  · have hw : Computable fun l : List ℕ => (coded p f).clock e (l.length-1) :=
      pr_clip.to_comp.comp ((Computable.const _).pair (h.comp
        (pr_timeKey.comp ((Primrec.const _).pair
          (Primrec.nat_sub.comp Primrec.list_length (.const _)))).to_comp))
    exact pr_clip.to_comp.comp (hw.pair
      (h.comp (pr_sendKey.comp ((Primrec.const _).pair .id)).to_comp))
  · exact pr_min.to_comp.comp ((Computable.const _).pair
      (h.comp (pr_actKey.comp ((Primrec.const _).pair (pr_written p))).to_comp))

end Effective

end Attainable
end
