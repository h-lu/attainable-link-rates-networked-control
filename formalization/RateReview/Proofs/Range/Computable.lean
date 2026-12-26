module

public import RateReview.Proofs.Range.Dyadic

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


open Nat.Partrec

def cTest (p : Plant) (e : ℕ) (z : SampleInput (Code × ℕ) ℕ) : Prop :=
  let c := z.1.1
  let r := z.1.2
  let a := z.2.1
  let t := z.2.2.1
  ready p (c,a+r,t) ∧
    under (oneLog (mulF z.2.2.2 (natF r)))
      (costCode (p,snap p (c,a+r,t)) (e,a,r))

theorem pr_cTest (p : Plant) (e : ℕ) : PrimrecPred (cTest p e) := by
  unfold cTest; fun_prop

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

variable {c : Code} {f : Stream} {x : Vec d}

theorem cTest_iff (hp : Valid p) (hf : Computes c f) (e : Edge p) {r : ℕ} (hr : 0 < r)
    (a : ℕ) (q : Fraction) :
    (∃ t, cTest p e.val ((c,r),a,t,q)) ↔ True ∧ rat q ≤ average (cost (coded p f) e) a r := by
  have he (t : ℕ) (ht : ready p (c,a+r,t)) :
      cTest p e.val ((c,r),a,t,q) ↔ rat q ≤ average (cost (coded p f) e) a r := by
    dsimp only [cTest]
    rw [and_iff_right ht,under,oneLog_val,rat_mulF,Rat.cast_mul,natF_val,hf.snap ht,
      (agree_initial p (a+r) f).costCode hp e le_rfl,average,le_div_iff₀ (Nat.cast_pos.mpr hr)]
  rw [true_and]
  exact ⟨fun ⟨t,ht⟩ => (he t ht.1).mp ht,fun h => (hf.ready p (a+r)).exists.imp
    fun t ht => (he t ht).mpr h⟩

theorem bound_by_inf {g : ℕ → ℕ → ℝ} {u B : ℝ} {v : ℕ → ℝ} {M : ℝ}
    (hu : 0 ≤ u) (huB : u < B) (hv : ∀ m, 0 ≤ v m) (h0 : ∀ m t, 0 ≤ g m t) (hg : ∀ m t, g m t ≤ M)
    (he : ∀ m y, 0 ≤ y → y < B → (v m ≤ y ↔ ∀ t, g m t ≤ y)) :
    (⨅ m, v m) ≤ u ↔ (⨅ m, ⨆ t, g m t) ≤ u := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min huB h')
    obtain ⟨m,hm⟩ := exists_lt_of_ciInf_lt (h.trans_lt hy)
    obtain ⟨hyB,hyv⟩ := lt_min_iff.mp hy'
    have hlow : BddBelow (range (fun n => ⨆ t, g n t)) :=
      ⟨0,forall_mem_range.mpr fun n => (h0 n 0).trans (le_ciSup
        ⟨M,forall_mem_range.mpr (hg n)⟩ 0)⟩
    exact hyv.not_ge ((ciInf_le hlow m).trans (ciSup_le
      ((he m y (hu.trans hy.le) hyB).mp hm.le)))
  · intro h
    by_contra! h'
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min huB h')
    obtain ⟨m,hm⟩ := exists_lt_of_ciInf_lt (h.trans_lt hy)
    obtain ⟨hyB,hyv⟩ := lt_min_iff.mp hy'
    have hlow : BddBelow (range v) := ⟨0,forall_mem_range.mpr hv⟩
    exact hyv.not_ge ((ciInf_le hlow m).trans
      ((he m y (hu.trans hy.le) hyB).mpr
        ((ciSup_le_iff ⟨M,forall_mem_range.mpr (hg m)⟩).mp hm.le)))

def cVector (p : Plant) (j : Pricing d) (B : Fraction) (z : ℕ × ℕ × ℕ) : RatVec d :=
  fun i => sample B (cTest p (j i)) (((candidate z.1).2,z.2.1),z.2.2)

theorem pr_cVector (p : Plant) (j : Pricing d) (B : Fraction) :
    Primrec (cVector p j B) :=
  pr_vec fun i => (pr_sample B (pr_cTest p (j i))).comp
    (((Primrec.snd.comp (pr_candidate.comp .fst)).pair (.comp .fst .snd)).pair (.comp .snd .snd))

theorem cVector_iff (hb : BinaryDesign p j) {B : Fraction} (hx : x ∈ subpeak d (rat B))
    {n : ℕ} (hf : Computes (candidate n).2 f) :
    (∀ i, (⨅ r : ℕ, ⨆ s : ℕ, point (cVector p j B (n,r+1,s+1)) i) ≤ x i) ↔
      Meets (coded p f) (fill p j x) := by
  have hl := coded_legal hb.1 f
  rw [meets_iff hb hl (fun i => (hx i).1)]
  apply forall_congr'
  intro i
  refine bound_by_inf (M := 1) (hx i).1 (hx i).2 (fun m => ?_)
    (fun m t => average_nonneg (hl.cost_nonneg _) t _) (fun m t =>
    average_le (hl.binary_le hb.2.1 _) t (Nat.succ_pos m)) ?_
  · have hB := (hx i).1.trans (hx i).2.le
    refine le_trans ?_ (le_ciSup (c := 0) ⟨(rat B : ℝ),forall_mem_range.mpr
      (fun s => (sample_mem hB (cTest p (j i)) _).2.2)⟩)
    exact (sample_mem hB (cTest p (j i)) _).2.1
  · intro m y hy hyB
    exact (sample_iff hy hyB (cTest_iff hb.1 hf (selected hb.2.2 i)
      (Nat.succ_pos m))).trans (by simp)

theorem subpeak_of_box (hroom : Room d h β) (hx : x ∈ box d h) : x ∈ subpeak d β :=
  fun i => ⟨(hx i).1,(hx i).2.trans_lt (Rat.cast_lt.mpr hroom.2.2.1)⟩

theorem compute_desc (hb : BinaryDesign p j) (τ : Row) (hroom : Room d h β) :
    CDescription h β (box d h ∩ pricedRegion p j τ .C) := by
  obtain ⟨B,rfl⟩ := fraction_surj β
  have hB : (0:ℝ) ≤ rat B := Rat.cast_nonneg.mpr (hroom.2.1.trans hroom.2.2.1).le
  refine ⟨_,cVector p j B,eligible_pi2 p τ,(pr_cVector _ _ _).to_comp,?_,?_⟩
  · intro t
    exact ⟨fun i => (sample_mem hB (cTest p (j i)) _).1,
      fun i => (sample_mem hB (cTest p (j i)) _).2⟩
  ext x
  apply and_congr_right
  intro hx
  have hx' := subpeak_of_box hroom hx
  constructor
  · rintro ⟨s,hs,hm,ha⟩
    obtain ⟨u,hu,hf⟩ := candidate_of_safe hb.1 hs ha
    have he : candidate (Encodable.encode u) = u := Denumerable.ofNat_encode _
    refine ⟨Encodable.encode u,by rw [he]; exact hu,?_⟩
    exact (cVector_iff hb hx' (n := Encodable.encode u) (f := serial s) (by rw [he]; exact hf)).mpr
      ((serial_meets hs.legal _).mpr hm)
  · rintro ⟨n,hg,hv⟩
    obtain ⟨hr,f,hf,hs⟩ := (eligible_iff hb.1).mp hg
    exact ⟨_,⟨_,hr,hs⟩,(cVector_iff hb hx' hf).mp hv,coded_computable _ hf.computable⟩

end Necessity

end Attainable
end
