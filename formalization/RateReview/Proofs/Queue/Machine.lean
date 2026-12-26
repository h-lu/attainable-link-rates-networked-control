module

public import RateReview.Proofs.Queue.Uniform

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

variable {p : ℕ → ℕ} {e : ℕ → Event Symbol}

variable {M : Mission Symbol} (D : M.Solver)

open Mission Phase

theorem generates {f : ℕ → Trace} (hf : ∀ y, M.accepts 0 (f y))
    (hr : Computable fun z : ℕ × ℕ => f z.1 z.2) :
    Regular (fun z : ℕ × ℕ => (D.produce 0 (f z.1)).commands z.2) := by
  let := finCode D.Command
  let ask (y : ℕ) (l : List D.Command) (c : D.Command) :=
    some (if (c.1 : Phase D) = choose then f y (D.number l) else f y 0)
  let P (z : (ℕ × List D.Command) × D.Command) :=
    D.law.next z.1.2 z.2 ∧ z.2.2.1 = ask z.1.1 z.1.2 z.2
  have hp : ComputablePred P := by
    have hx : PrimrecPred (fun c : D.Command => (c.1 : Phase D) = choose) :=
      ⟨inferInstance,Primrec.dom_finite _⟩
    have ha : Computable (fun z : (ℕ × List D.Command) × D.Command => ask z.1.1 z.1.2 z.2) :=
      (Primrec.dom_finite (@some Symbol)).to_comp.comp
        (c_ite (preimage hx.computablePred Computable.snd)
          (hr.comp (.pair (Computable.fst.comp .fst) (D.c_number.comp (Computable.snd.comp .fst))))
          (hr.comp (.pair (Computable.fst.comp .fst) (.const _))))
    have hb := (Primrec.dom_finite fun c : D.Command => c.2.1).to_comp
    exact conjunction (preimage D.law.pr_next.computablePred (.pair (Computable.snd.comp .fst) .snd))
      (preimage (Primrec.eq (α := Option Symbol)).computablePred ((hb.comp .snd).pair ha))
  apply unique (u := fun y => (D.produce 0 (f y)).commands) hp
  intro y i c
  let W := D.produce 0 (f y)
  have h := (D.plays (hf y)).through i
  change D.law.next (initial W.commands i) c ∧ c.2.1 = ask y (initial W.commands i) c ↔ _
  rw [D.law.next_iff h,W.state,D.engine.valid_iff]
  have he (x : D.Command) (hh : x.1 = (W.pos i).1) :
      ask y (initial W.commands i) x = W.ask i := by
    unfold ask
    rw [D.number_eq (f y 0) h,W.state,hh]
    rfl
  constructor
  · rintro ⟨⟨_,hc⟩,ha⟩
    rw [he c (congrArg Prod.fst hc)] at ha
    rw [hc,ha]; rfl
  · rintro rfl
    exact ⟨(D.engine.valid_iff _ _).mp (by rw [← W.state]; exact D.plays (hf y) i),
      (he _ rfl).symm⟩

theorem sends {f : ℕ → Trace} (hf : ∀ y, M.accepts 0 (f y))
    (hr : Computable fun z : ℕ × ℕ => f z.1 z.2) :
    Regular (fun z : ℕ × ℕ => send D (f z.1) z.2) :=
  (regular hr).pair (generates D hf hr)

end Queue

end Attainable
end
