module

public import RateReview.Proofs.Slow.Separation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


open scoped Topology

def quoteF (a : Price) (q : RatVec 2) :=
  addF (mulF a.1 (get 0 q)) (mulF a.2 (get 1 q))

def pad (q : RatVec 2) (m : ℕ) : RatVec 2 := fun i => addF (q i) (epsF m)

@[fun_prop] theorem pr_quoteF : Primrec (fun t : Price × RatVec 2 => quoteF t.1 t.2) := by
  unfold quoteF
  fun_prop

@[fun_prop] theorem pr_pad : Primrec (fun t : RatVec 2 × ℕ => pad t.1 t.2) := by
  apply pr_vec
  intro i
  change Primrec (fun t : RatVec 2 × ℕ => addF (get i t.1) (epsF t.2))
  fun_prop

theorem quote_eq (a : Price) (q : RatVec 2) :
    (rat (quoteF a q) : ℝ) = pay a (point q) := by
  simp [quoteF,Necessity.get,pay,point]

theorem pad_eq (q : RatVec 2) (m : ℕ) : point (pad q m) = relax m (point q) := by
  funext i
  simp [pad,point,relax]

def checkPrice (t : Price × RatVec 2 × List (RatVec 2)) :=
  ¬ (0 ≤ (rat t.1.1 : ℝ) ∧ 0 ≤ (rat t.1.2 : ℝ)) ∨
    ∃ b ∈ t.2.2, (rat (quoteF t.1 b) : ℝ) ≤ rat (quoteF t.1 t.2.1)

theorem pr_checkPrice : PrimrecPred checkPrice := by
  refine PrimrecPred.or (PrimrecPred.not (PrimrecPred.and
    (pr_nonneg.comp (.comp .fst .fst)) (pr_nonneg.comp (.comp .snd .fst)))) ?_
  apply PR.exists_mem (by fun_prop)
  have hr : Primrec (fun p : (Price × RatVec 2 × List (RatVec 2)) × RatVec 2 =>
      (quoteF p.1.1 p.2,quoteF p.1.1 p.1.2.1)) := by fun_prop
  exact pr_rat_le.comp hr

def trial (A : BoundArray) (t : RatVec 2 × ℕ) :=
  let v := Denumerable.ofNat (ℕ × Price) t.2
  checkPrice (v.2,pad t.1 v.1,vertices A v.1)

theorem c_trial {A} (hA : Computable A) : ComputablePred (trial A) := by
  unfold trial
  dsimp only
  apply Effective.preimage pr_checkPrice.computablePred
  exact .pair (Primrec.to_comp (by fun_prop)) (.pair (Primrec.to_comp (by fun_prop))
    ((c_vertices hA).comp (Primrec.to_comp (by fun_prop))))

theorem membership_iff {A : BoundArray} {q : RatVec 2} :
    point q ∈ body A ↔ ∀ n, trial A (q,n) := by
  rw [body_iff]
  constructor
  · intro h n
    let t := Denumerable.ofNat (ℕ × Price) n
    specialize h t.1
    apply or_iff_not_imp_left.mpr
    rw [not_not]
    intro he
    have h' := (rational_prices (List.cons_ne_nil _ _)).mp h t.2 he.1 he.2
    simp only [quote_eq,pad_eq]
    exact h'
  intro h m
  apply (rational_prices (List.cons_ne_nil _ _)).mpr
  intro a ha hb
  specialize h (Encodable.encode (m,a))
  simp only [trial,Denumerable.ofNat_encode,checkPrice,quote_eq,pad_eq] at h
  exact h.resolve_left (not_not.mpr ⟨ha,hb⟩)

def readQ (n : ℕ) : RatVec 2 := fun i =>
  let q := Denumerable.ofNat Price n
  if i = 0 then q.1 else q.2

@[fun_prop] theorem pr_readQ : Primrec readQ := by
  apply pr_vec
  intro i
  by_cases hi : i = 0 <;> simp only [readQ,hi,ite_true,ite_false] <;> fun_prop

def number (q : RatVec 2) := Encodable.encode (q 0,q 1)

@[fun_prop] theorem pr_number : Primrec number := by
  exact Primrec.encode.comp ((pr_get 0).pair (pr_get 1))

@[simp] theorem readQ_encode (q : RatVec 2) : readQ (number q) = q := by
  funext i
  have he : Denumerable.ofNat Price (number q) = (q 0,q 1) := Denumerable.ofNat_encode _
  simp only [readQ,he]
  fin_cases i <;> simp

def eligible (A : BoundArray) (n : ℕ) := point (readQ n) ∈ slowBox ∩ body A

theorem pi2_eligible {A} (hA : Computable A) : Pi2 (eligible A) := by
  refine ⟨fun t => point (readQ t.1) ∈ slowBox ∧ trial A (readQ t.1,t.2.1),
    conjunction (Effective.preimage (f := fun t : ℕ × ℕ × ℕ => readQ t.1) (pr_in_box 2 (3/4)).computablePred
      (pr_readQ.to_comp.comp .fst)) (Effective.preimage (f := fun t : ℕ × ℕ × ℕ => (readQ t.1,t.2.1)) (c_trial hA)
        (.pair (pr_readQ.to_comp.comp .fst) (.comp .fst .snd))),fun n => ?_⟩
  simp only [eligible,mem_inter_iff,membership_iff,exists_const]
  exact ⟨fun h a => ⟨h.1,h.2 a⟩,fun h => ⟨(h 0).1,fun a => (h a).2⟩⟩

end Slow

end Attainable
end
