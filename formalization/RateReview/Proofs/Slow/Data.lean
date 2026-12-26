module

public import RateReview.Proofs.Slow.Membership

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


open scoped Topology

variable {A : BoundArray}

def rounded (l : List (Column 2)) : RatVec 2 := fun i => upperDigit i l

theorem pr_rounded : Primrec rounded := pr_vec (fun i => pr_upperDigit i)

def tree (A : BoundArray) (t : List (Column 2) × List ℕ) :=
  ∀ i < t.1.length, ∀ k < t.1.length, trial A (rounded (t.1.take i),k)

theorem c_tree (hA : Computable A) : ComputablePred (tree A) := by
  unfold tree
  apply c_forall (Primrec.to_comp (by fun_prop))
  apply c_forall (Primrec.to_comp (by fun_prop))
  let g := fun z : ((List (Column 2) × List ℕ) × ℕ) × ℕ => (rounded (z.1.1.1.take z.1.2),z.2)
  have hg : Primrec g := by
    unfold g
    exact (pr_rounded.comp (PR.take.comp (Primrec.pair (.comp .snd .fst)
      (.comp .fst (.comp .fst .fst))))).pair .snd
  exact Effective.preimage (c_trial hA) hg.to_comp

theorem take_initial {α : Type} {i n : ℕ} {a : ℕ → α} (hi : i ≤ n) :
    (initial a n).take i = initial a i := by
  apply List.ext_getElem
  · simp [initial,hi]
  intro k hk hk'
  simp [initial]

theorem analytic_data (hA : Computable A) :
    EffectiveAnalytic (3/4) (slowBox ∩ body A) := by
  refine ⟨tree A,c_tree hA,fun x => ?_⟩
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨a,ha⟩ := exists_name (x := x) fun i =>
      ⟨(hx i).1,(hx i).2.trans_lt (by norm_num)⟩
    refine ⟨hx,a,fun _ => 0,ha,fun n i hi k _ => ?_⟩
    apply membership_iff.mp
    simp only [length_initial] at hi
    rw [take_initial (le_of_lt hi)]
    exact envelope_upper _ (fun t => (upperDigit_bounds ha t i).1) h
  · rintro ⟨hx,a,f,ha,h⟩
    refine ⟨hx,?_⟩
    have hh : Tendsto (fun i => point (rounded (initial a i))) atTop (𝓝 x) :=
      tendsto_pi_nhds.mpr (fun t => upperDigit_lim ha t)
    apply isClosed_closure.mem_of_tendsto hh
    refine Eventually.of_forall fun i => membership_iff.mpr fun k => ?_
    specialize h (i+k+1)
    simp only [tree,length_initial] at h
    simpa only [take_initial (show i ≤ i+k+1 by omega)] using h i (by omega) k (by omega)

theorem nominal_data (hA : Computable A) :
    NominalList (3/4) (compatibleTuple (body A)) false := by
  let P := fun n => ∃ i, ¬ trial A (readQ n,i)
  have hP : REPred P :=
    re_exists (P := fun t : ℕ × ℕ => ¬ trial A (readQ t.1,t.2))
      (Effective.preimage (f := fun t : ℕ × ℕ => (readQ t.1,t.2)) (c_trial hA)
        (.pair (pr_readQ.to_comp.comp .fst) .snd)).not
  obtain ⟨m,hm,he⟩ := halts_index hP
  let L := fun t : RatVec 2 × ℕ => point t.1 ∈ slowBox ∧ t.2 = m (number t.1)
  have hL : PrimrecPred L :=
    ((pr_in_box 2 (3/4)).comp Primrec.fst).and
      (Primrec.eq.comp .snd (hm.comp (pr_number.comp .fst)))
  have hx (q : RatVec 2) : NeverHalts (m (number q)) ↔ point q ∈ body A := by
    simp [he,P,membership_iff]
  refine ⟨L,hL.computablePred.to_re,fun t ht => ⟨ht.1,by simp⟩,?_⟩
  simp only [compatibleTuple,reduceCtorEq,ite_false]
  ext x
  constructor
  · rintro ⟨h, q,⟨h₁,h₂⟩,h₃⟩
    exact ⟨h,(q,_),⟨h₁,rfl⟩,(hx _).mpr h₂,h₃⟩
  · rintro ⟨h,⟨q,n⟩,⟨h₁,h'⟩,h₂,h₃⟩
    change n = m (number q) at h'
    subst n
    exact ⟨h,q,⟨h₁,(hx _).mp h₂⟩,h₃⟩

theorem d_data (hA : Computable A) : DDescription (3/4) (7/8) (rationalUpper (body A)) := by
  let T (i : Fin 2) (z : SampleInput ℕ ℕ) := (rat z.2.2.2 : ℝ) ≤ point (readQ z.1) i
  have hT (i : Fin 2) : PrimrecPred (T i) := by
    have h : Primrec (fun z : SampleInput ℕ ℕ => (z.2.2.2,get i (readQ z.1))) := by fun_prop
    exact pr_rat_le.comp h
  obtain ⟨B,hB⟩ := fraction_surj (7/8)
  let a (t : ℕ × ℕ) : RatVec 2 := fun i => sample B (T i) t
  refine ⟨eligible A,a,pi2_eligible hA,(pr_vec (g := a) fun i =>
    pr_sample B (hT i)).to_comp,fun t => ?_,?_⟩
  · have hh (i) := sample_mem (B := B) (by rw [hB]; norm_num) (T i) t
    exact ⟨fun i => (hh i).1,fun i => by rw [← hB]; exact (hh i).2⟩
  ext x
  have he (hx : x ∈ slowBox) (j : ℕ) (i : Fin 2) :
      (⨆ s : ℕ, point (a (j,s+1)) i) ≤ x i ↔ point (readQ j) i ≤ x i := by
    have hb : x i < (rat B : ℝ) := (hx i).2.trans_lt (by rw [hB]; norm_num)
    have ht := sample_iff (T := T i) (a := j) (P := fun _ => True)
      (F := fun _ => point (readQ j) i) (hx i).1 hb (fun _ _ => by simp [T])
    simpa [a,point] using ht
  constructor
  · rintro ⟨hx,q,hq,hle⟩
    exact ⟨hx,number q,by simpa only [eligible,readQ_encode] using hq,
      fun i => (he hx _ i).mpr (by simpa only [readQ_encode] using hle i)⟩
  · rintro ⟨hx,j,hj,h⟩
    exact ⟨hx,readQ j,hj,fun i => (he hx j i).mp (h i)⟩

theorem c_of_d {d : ℕ} {U : Set (Vec d)} {h β : ℚ} (hd : DDescription h β U) :
    CDescription h β U := by
  obtain ⟨G,a,hG,ha,hd,rfl⟩ := hd
  refine ⟨G,fun t => a (t.1,t.2.2),hG,
    ha.comp (g := fun t : ℕ × ℕ × ℕ => (t.1,t.2.2))
      (Primrec.to_comp (by fun_prop)),fun _ => hd _,?_⟩
  simp only [ciInf_const]

end Slow

end Attainable
end
