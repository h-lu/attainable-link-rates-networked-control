module

public import RateReview.Proofs.Merge.Envelope
public import RateReview.Proofs.Line.Section
public import RateReview.Proofs.Contest.Levels

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}


open Contest

def failure (n a i j : ℕ) := Contest.slice n (Nat.pair a (Nat.pair i j))
def Fourth (n : ℕ) := ∃ a, ∀ i, ∃ j, NeverHalts (failure n a i j)

def node (n : ℕ) (l : List ℕ) := Contest.slice n (Encodable.encode l)
def Analytic (n : ℕ) := ∃ x : ℕ → ℕ, ∀ k, halts (node n (initial x k))

@[fun_prop] theorem pr_failure : Primrec fun z : ℕ × ℕ × ℕ × ℕ =>
    failure z.1 z.2.1 z.2.2.1 z.2.2.2 := by unfold failure; fun_prop

@[fun_prop] theorem pr_node : Primrec fun z : ℕ × List ℕ => node z.1 z.2 := by
  unfold node; fun_prop

theorem fourth (h : Sigma4 L) : Reduces L Fourth := by
  obtain ⟨T,ht,he⟩ := h
  have ha : ComputablePred fun z : (ℕ × ℕ) × ℕ =>
      ¬T (z.1.1,z.1.2.unpair.1,z.1.2.unpair.2.unpair.1,z.1.2.unpair.2.unpair.2,z.2) :=
    (Effective.preimage ht (by fun_prop)).not
  obtain ⟨f,hf,hf'⟩ := indices (Necessity.re_exists ha)
  refine ⟨_,hf,fun n => ?_⟩
  rw [he,Fourth]
  apply exists_congr
  intro a
  apply forall_congr'
  intro i
  apply exists_congr
  intro j
  change _ ↔ ¬halts _
  simp [failure,← hf']

theorem analytic (h : Sigma11 L) : Reduces L Analytic := by
  obtain ⟨T,ht,he⟩ := h
  have ha : ComputablePred (fun z : ℕ × ℕ => T (z.1,License.decode [] z.2)) :=
    preimage ht (by fun_prop)
  have hr : REPred (fun z : ℕ × ℕ => T (z.1,License.decode [] z.2)) := by
    simpa using Necessity.re_exists (preimage (f := @Prod.fst (ℕ × ℕ) ℕ) ha .fst)
  obtain ⟨f,hf,hf'⟩ := indices hr
  refine ⟨_,hf,fun n => ?_⟩
  simp [he,Analytic,node,← hf',License.decode]

end Index

end Attainable
end
