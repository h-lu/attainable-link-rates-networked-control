module

public import Statement

/-! Elementary computable predicates and a nonrecursive language for each
level that occurs in the cumulative-excess problem. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem preimage {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) :=
  ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk p hf) hp

theorem conjunction {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  have hb := (Primrec.dom_finite fun w : Bool × Bool => w.1 && w.2).to_comp
  refine ⟨inferInstance,(hb.comp (hp.decide.pair hq.decide)).of_eq ?_⟩
  intro a
  simp

theorem disjunction {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∨ q a := by
  exact (conjunction hp.not hq.not).not.of_eq fun _ => by tauto

theorem sigma1_sigma2 {p : ℕ → Prop} (hp : Sigma1 p) : Sigma2 p := by
  obtain ⟨T,hT,he⟩ := hp
  refine ⟨fun t => T (t.1,t.2.1), preimage hT (.pair .fst (.comp .fst .snd)),?_⟩
  intro n
  simp [he]

theorem sigma2_sigma3 {p : ℕ → Prop} (hp : Sigma2 p) : Sigma3 p := by
  obtain ⟨T,hT,he⟩ := hp
  refine ⟨fun t => T (t.1,t.2.1,t.2.2.1),
    preimage hT (.pair .fst (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))),?_⟩
  intro n
  simp [he]

theorem sigma3_sigma4 {p : ℕ → Prop} (hp : Sigma3 p) : Sigma4 p := by
  obtain ⟨T,hT,he⟩ := hp
  refine ⟨fun t => T (t.1,t.2.1,t.2.2.1,t.2.2.2.1),
    preimage hT (.pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd))
      (.comp .fst (.comp .snd (.comp .snd .snd)))))),?_⟩
  intro n
  simp [he]

open Nat.Partrec

def halts (n : ℕ) : Prop := ((Denumerable.ofNat Code n).eval 0).Dom

theorem sigma1_halts : Sigma1 halts := by
  let f (z : ℕ × ℕ) := Code.evaln z.2 (Denumerable.ofNat Code z.1) 0
  have hf : Primrec f := Code.primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair (.const 0))
  refine ⟨fun z => (f z).isSome = true,
    (Primrec.eq.comp (Primrec.option_isSome.comp hf) (.const true)).computablePred,?_⟩
  intro n
  simp [halts,Code.eval_eq_rfindOpt,Nat.rfindOpt_dom,f,Option.isSome_iff_exists]

theorem pi1_never : Pi1 NeverHalts := by
  obtain ⟨T,hT,he⟩ := sigma1_halts
  refine ⟨_,hT.not,fun n => ?_⟩
  change ¬ halts n ↔ _
  rw [he]
  exact not_exists

theorem undecidable_halts : ¬ ComputablePred halts := by
  intro h
  apply ComputablePred.halting_problem 0
  exact (preimage h Computable.encode).of_eq fun c => by simp [halts]

theorem undecidable_never : ¬ ComputablePred NeverHalts := by
  intro h
  exact undecidable_halts (h.not.of_eq fun n => not_not)

theorem hard_burst_language (τ : Row) (X : Kind) (b : Excess) :
    ∃ L, burstLevel b τ X L ∧ ¬ ComputablePred L := by
  have h₂ := sigma1_sigma2 sigma1_halts
  have h₃ := sigma2_sigma3 h₂
  cases X <;> cases τ <;> cases b <;>
    first
    | exact ⟨halts,sigma1_halts,undecidable_halts⟩
    | exact ⟨halts,h₂,undecidable_halts⟩
    | exact ⟨halts,h₃,undecidable_halts⟩
    | exact ⟨NeverHalts,pi1_never,undecidable_never⟩

theorem pr_read_size : Primrec (fun n => (readPlant n).links.length) :=
  Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.ofNat RawPlant)))

theorem pr_input_size : Primrec (fun n => (plantPart n).links.length) :=
  pr_read_size.comp (Primrec.fst.comp Primrec.unpair)

theorem pr_pricePart : Primrec pricePart :=
  (Primrec.ofNat _).comp (Primrec.snd.comp Primrec.unpair)

end Effective

end Attainable
end
