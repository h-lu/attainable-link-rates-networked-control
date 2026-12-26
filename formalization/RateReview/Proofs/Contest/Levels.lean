module

public import RateReview.Proofs.Script.Install

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec


def slice (n j : ℕ) := Encodable.encode (Code.curry (Denumerable.ofNat Code n) j)

def done (n t : ℕ) : Prop := (Code.evaln t (Denumerable.ofNat Code n) 0).isSome = true

@[fun_prop] theorem pr_slice : Primrec (fun z : ℕ × ℕ => slice z.1 z.2) :=
  Primrec.encode.comp (Code.primrec₂_curry.comp ((Primrec.ofNat _).comp .fst) .snd)

@[fun_prop] theorem pr_done : PrimrecPred (fun z : ℕ × ℕ => done z.1 z.2) := by
  unfold done; fun_prop

theorem halts_iff (n) : halts n ↔ ∃ t, done n t := by
  simp [halts,done,Code.eval_eq_rfindOpt,Nat.rfindOpt_dom,Option.isSome_iff_exists]

theorem never_iff (n) : NeverHalts n ↔ ∀ t, ¬ done n t := by
  change ¬halts _ ↔ _
  rw [halts_iff,not_exists]

theorem slice_iff (n j) :
    halts (slice n j) ↔ ((Denumerable.ofNat Code n).eval (Nat.pair j 0)).Dom := by
  rw [halts,slice,Denumerable.ofNat_encode,Code.eval_curry]

theorem indices {T : ℕ × ℕ → Prop} (h : REPred T) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n m, T (n,m) ↔ halts (slice (f n) m) := by
  let g (n : ℕ) := (n.unpair.1,n.unpair.2.unpair.1)
  have hg : Primrec g := by unfold g; fun_prop
  unfold REPred at h
  have hr : Partrec (fun n => (Part.assert (T (g n)) fun _ => Part.some ()).map
      (fun _ => (0:ℕ))) := (h.comp hg.to_comp).map (Computable.const 0).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hr)
  exact ⟨fun n => Encodable.encode (Code.curry c n),
    Primrec.encode.comp (Code.primrec₂_curry.comp (.const _) .id),
    fun n m => by simp [slice_iff,Code.eval_curry,hc,g,Nat.unpair_pair,Part.assert]⟩

def Second (n : ℕ) := ∃ m, NeverHalts (slice n m)

def Third (n : ℕ) := ∃ m, ∀ k, halts (slice n (Nat.pair m k))

variable {L : ℕ → Prop}

def Reduces (L V : ℕ → Prop) := ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, L n ↔ V (f n)

theorem first (h : Sigma1 L) : Reduces L halts := by
  obtain ⟨T,ht,he⟩ := h
  obtain ⟨f,hf,hf'⟩ := Necessity.halts_index (Necessity.re_exists ht)
  exact ⟨_,hf,fun n => by rw [he]; exact (not_iff_not.mp (hf' n).symm)⟩

theorem negative (h : Pi1 L) : Reduces L NeverHalts := by
  obtain ⟨T,ht,he⟩ := h
  obtain ⟨f,hf,hf'⟩ := Necessity.halts_index (Necessity.re_exists ht.not)
  exact ⟨_,hf,fun n => by simp [hf',he]⟩

theorem second (h : Sigma2 L) : Reduces L Second := by
  obtain ⟨T,ht,he⟩ := h
  have ha : ComputablePred (fun z : (ℕ × ℕ) × ℕ => ¬T (z.1.1,z.1.2,z.2)) :=
    (Effective.preimage ht (by fun_prop)).not
  obtain ⟨f,hf,hf'⟩ := indices (Necessity.re_exists ha)
  refine ⟨_,hf,fun n => ?_⟩
  rw [he,Second]
  apply exists_congr
  intro a
  change _ ↔ ¬halts _
  simp [← hf']

theorem third (h : Sigma3 L) : Reduces L Third := by
  obtain ⟨T,ht,he⟩ := h
  have ha : ComputablePred (fun z : (ℕ × ℕ) × ℕ =>
      T (z.1.1,z.1.2.unpair.1,z.1.2.unpair.2,z.2)) := preimage ht (by fun_prop)
  obtain ⟨f,hf,hf'⟩ := indices (Necessity.re_exists ha)
  exact ⟨_,hf,fun n => by simp only [he,Third,← hf',Nat.unpair_pair]⟩

end Contest

end Attainable
end
