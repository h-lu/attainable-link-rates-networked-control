module

public import RateReview.Proofs.Relay.Write

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Relay
open Effective Score Grid Counter


open Mission Phase
variable {A : Type} [Fintype A] {M : Mission A} {D : M.Solver}


namespace Timing
variable {e : ℕ → Event A} {n : ℕ} {f : ℕ → A} {p : ℕ → ℕ}

theorem regular (h : Timing e n f p) (he : Regular e) : Computable p ∧ Regular f := by
  let P (b i : ℕ) := b < i ∧ ∃ a, e i = .mark a
  have hp : ComputablePred (fun z : ℕ × ℕ => P z.1 z.2) :=
    conjunction (by fun_prop) ((he.comp Computable.snd).test (fun x => ∃ a, x = .mark a))
  have hex (b) : ∃ i, P b i :=
    ⟨p (b+1),h.strict.id_le _,_,h.atTime _⟩
  let g (b) := Nat.find (hex b)
  have hg : Computable g := c_min hp (fun _ => Nat.find_spec _) (fun _ _ => Nat.find_min _)
  have hc : Computable p := by
    apply c_rec (step := fun z => g z.2) (hg.comp .snd)
    intro i
    change p (i+1) = Nat.find (hex (p i))
    symm
    apply (Nat.find_eq_iff _).mpr
    refine ⟨⟨h.strict (by omega),_,h.atTime _⟩,fun j hj => ?_⟩
    rintro ⟨hi,a,ha⟩
    rw [h.wait (i+1) j hi hj] at ha
    contradiction
  let get : Event A → A := fun x => match x with | .mark a => a | _ => f 0
  have heq : (fun i => get (e (p i))) = f := funext fun i => by rw [h.atTime]
  exact ⟨hc,heq ▸ (he.comp hc).map get⟩

end Timing

namespace Mission.Solver
variable (D : M.Solver)

theorem room_one (a : A) : known D.engine.k (some 1) :=
  (show known D.engine.k (some 2) ∧ known D.engine.k (some 1) from
    D.engine.enough (delay a) none).2

def bit (l : List D.Command) (i : ℕ) :=
  atBit (k := D.engine.k) ((D.law.row l).getD i D.engine.screen.blank).2 (some 1)

theorem find_bit (l : List D.Command) : ∃ i, D.bit l i = false := by
  refine ⟨l.length+1,?_⟩
  rw [bit,List.getD_eq_default (D.law.row l) D.engine.screen.blank (by simp)]
  exact blank_bit _ _

def number (l : List D.Command) := Nat.find (D.find_bit l)

theorem number_eq {u : ℕ → D.Command} {i} (a : A) (h : D.law.Through u i) :
    D.number (initial u i) = (D.law.state u i).2 1 := by
  have hb (j) : D.bit (initial u i) j = true ↔ j < (D.law.state u i).2 1 := by
    have he := congrArg (fun z => z.here) (h.view j)
    change (D.law.row _).getD j _ = _ at he
    rw [bit,he]
    exact here_bit (D.room_one a) (D.law.state u i).2 j
  exact (Nat.find_eq_iff _).mpr ⟨by rw [← Bool.not_eq_true,hb]; omega,
    fun j hj => by rw [(hb _).mpr hj]; decide⟩

theorem c_number [Primcodable D.Command] : Computable D.number := by
  let := finCode D.engine.screen.X
  have hf : Primrec (fun x : D.engine.screen.X => atBit (k := D.engine.k) x.2 (some 1)) :=
    Primrec.dom_finite _
  have hh : Primrec fun z : List D.Command × ℕ => D.bit z.1 z.2 :=
    hf.comp ((Primrec.list_getD _).comp (D.law.pr_row.comp .fst) .snd)
  exact c_min (P := fun l i => D.bit l i = false)
    (Primrec.eq.comp hh (.const false)).computablePred
    (fun l => Nat.find_spec (D.find_bit l)) (fun l _ => Nat.find_min (D.find_bit l))


theorem produces {n} {f : ℕ → A} (hf : M.accepts n f) (hr : Regular f) :
    Regular (D.produce n f).commands := by
  let W := D.produce n f
  let := finCode A
  let := finCode D.Command
  let ask (l : List D.Command) (c : D.Command) :=
    if l.length < n then none else
    some (if (c.1 : Phase D) = choose then f (D.number l) else f 0)
  let P (z : List D.Command × D.Command) := D.law.next z.1 z.2 ∧ z.2.2.1 = ask z.1 z.2
  have hp : ComputablePred P := by
    have hx : PrimrecPred (fun c : D.Command => (c.1 : Phase D) = choose) :=
      ⟨inferInstance,Primrec.dom_finite _⟩
    have ha : Computable (fun z : List D.Command × D.Command => ask z.1 z.2) :=
      c_ite (by fun_prop) (.const _) ((Primrec.dom_finite (@some A)).to_comp.comp
        (c_ite (preimage hx.computablePred Computable.snd)
          (hr.code.comp (D.c_number.comp Computable.fst)) (.const _)))
    have hb := (Primrec.dom_finite fun c : D.Command => c.2.1).to_comp
    exact conjunction D.law.pr_next.computablePred
      (preimage (Primrec.eq (α := Option A)).computablePred ((hb.comp .snd).pair ha))
  apply Law.unique hp
  intro i c
  have h := (D.plays hf).through i
  change D.law.next (initial W.commands i) c ∧ c.2.1 = ask (initial W.commands i) c ↔ _
  rw [D.law.next_iff h,W.state,D.engine.valid_iff]
  have he (x : D.Command) (hh : x.1 = (W.pos i).1) :
      ask (initial W.commands i) x = W.ask i := by
    unfold ask
    rw [length_initial,D.number_eq (f 0) h,W.state,hh]
    rfl
  constructor
  · rintro ⟨⟨_,hc⟩,ha⟩
    rw [he c (congrArg Prod.fst hc)] at ha
    rw [hc,ha]; rfl
  · rintro rfl
    exact ⟨(D.engine.valid_iff _ _).mp (by rw [← W.state]; exact D.plays hf i),
      (he _ rfl).symm⟩

end Mission.Solver


end Relay

end Attainable
end
