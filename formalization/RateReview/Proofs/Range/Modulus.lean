module

public import RateReview.Proofs.Range.Computable

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


open Nat.Partrec

theorem eligibleD_pi2 (p : Plant) (τ : Row) :
    Pi2 (fun n => eligibleD p τ (readDProgram n)) := by
  let T (z : ℕ × ℕ × ℕ) :=
    let u := readDProgram z.1
    goodRadius τ u.1.1 ∧ safetyTest p (u.1,z.2.1,z.2.2.unpair.1) ∧
      certified u.2 (z.2.1,z.2.2.unpair.2)
  have hT : PrimrecPred T := by unfold T; fun_prop
  refine ⟨T,hT.computablePred,fun n => ?_⟩
  constructor
  · rintro ⟨⟨hr,hs⟩,hc⟩ a
    obtain ⟨s,h⟩ := hs a
    obtain ⟨t,h'⟩ := hc a
    exact ⟨Nat.pair s t,by simpa only [T,Nat.unpair_pair] using And.intro hr (And.intro h h')⟩
  · intro h
    obtain ⟨_,hr,_⟩ := h 0
    refine ⟨⟨hr,fun a => ?_⟩,fun a => ?_⟩
    · obtain ⟨b,_,hs,_⟩ := h a
      exact ⟨_,hs⟩
    · obtain ⟨b,_,_,hc⟩ := h a
      exact ⟨_,hc⟩

def dTest (p : Plant) (e : ℕ) (z : SampleInput DProgram Window) : Prop :=
  let c := z.1.1.2
  let v := z.1.2
  let k := z.2.1.1
  let a := z.2.1.2.1
  let n := z.2.1.2.2
  let t := z.2.2.1
  1 ≤ k ∧ 1 ≤ n ∧ ready p (c,a+n,t) ∧ finished v (k+1,t) ∧ answer v (t,k) ≤ n ∧
    under (oneLog (mulF (addF z.2.2.2 (epsF k)) (natF n)))
      (costCode (p,snap p (c,a+n,t)) (e,a,n))

theorem pr_dTest (p : Plant) (e : ℕ) : PrimrecPred (dTest p e) := by
  unfold dTest; fun_prop

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

variable {u : DProgram} {f N : Stream} {x : Vec d}

def large (N : Stream) (w : Window) : Prop := 1 ≤ w.1 ∧ 1 ≤ w.2.2 ∧ N w.1 ≤ w.2.2

def deduction (s : Protocol p) (e : Edge p) (w : Window) :=
  average (cost s e) w.2.1 w.2.2 - tolerance w.1

theorem dTest_iff (hp : Valid p) (hf : Computes u.1.2 f) (hN : Computes u.2 N)
    (e : Edge p) (w : Window) (q : Fraction) :
    (∃ t, dTest p e.val (u,w,t,q)) ↔
      large N w ∧ rat q ≤ deduction (coded p f) e w := by
  obtain ⟨k,a,n⟩ := w
  have he (t : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (ht : ready p (u.1.2,a+n,t))
      (hv : finished u.2 (k+1,t)) :
      dTest p e.val (u,(k,a,n),t,q) ↔ large N (k,a,n) ∧
        rat q ≤ deduction (coded p f) e (k,a,n) := by
    dsimp only [dTest,large,deduction]
    simp only [hk,hn,ht,hv,true_and]
    rw [hN.answer hv (Nat.lt_succ_self k),under,oneLog_val,rat_mulF,Rat.cast_mul,natF_val,
      rat_addF,Rat.cast_add,epsF_val,hf.snap ht,
      (agree_initial p (a+n) f).costCode hp e le_rfl,le_sub_iff_add_le,average,
      le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  constructor
  · rintro ⟨t,h⟩
    exact (he t h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h
  · intro h
    obtain ⟨t,ht,hv⟩ := ((hf.ready p (a+n)).and (hN.eventually (k+1))).exists
    exact ⟨t,(he t h.1.1 h.1.2.1 ht hv).mpr h⟩

theorem window_iff (hb : BinaryDesign p j) {s : Protocol p} (hl : Legal p s)
    (hN : ∀ k, 1 ≤ k → 1 ≤ N k) :
    (∀ i w, large N w → deduction s (selected hb.2.2 i) w ≤ x i) ↔
      WindowBound s (fill p j x) N := by
  constructor
  · intro h k hk
    refine ⟨hN k hk,fun e a n hn => ?_⟩
    unfold fill
    split
    · next he =>
      have hw := h (Classical.choose he) (k,a,n) ⟨hk,(hN _ hk).trans hn,hn⟩
      rw [show selected hb.2.2 (Classical.choose he) = e from
        Fin.ext (Classical.choose_spec he),deduction,sub_le_iff_le_add] at hw
      exact hw
    · exact (average_le (hl.binary_le hb.2.1 e) a ((hN k hk).trans hn)).trans
        (le_add_of_nonneg_right (tolerance_pos _).le)
  · rintro hw i ⟨k,a,n⟩ ⟨hk,_,hn⟩
    have h := (hw k hk).2 (selected hb.2.2 i) a n hn
    rw [fill_selected hb.2.2] at h
    exact sub_le_iff_le_add.mpr h

def dVector (p : Plant) (j : Pricing d) (B : Fraction) (z : ℕ × ℕ) : RatVec d :=
  fun i => sample B (dTest p (j i)) (readDProgram z.1,z.2)

theorem pr_dVector (p : Plant) (j : Pricing d) (B : Fraction) :
    Primrec (dVector p j B) :=
  pr_vec fun i => (pr_sample B (pr_dTest p (j i))).comp ((pr_readDProgram.comp .fst).pair .snd)

theorem dVector_iff (hb : BinaryDesign p j) {B : Fraction} (hx : x ∈ subpeak d (rat B))
    {n : ℕ} (hf : Computes (readDProgram n).1.2 f)
    (hN : Computes (readDProgram n).2 N) (hn : ∀ k, 1 ≤ k → 1 ≤ N k) :
    (∀ i, (⨆ s : ℕ, point (dVector p j B (n,s+1)) i) ≤ x i) ↔
      WindowBound (coded p f) (fill p j x) N := by
  rw [← window_iff hb (coded_legal hb.1 f) hn]
  apply forall_congr'
  intro i
  exact sample_iff (T := dTest p (j i)) (a := readDProgram n)
    (P := large N) (F := deduction (coded p f) (selected hb.2.2 i))
    (hx i).1 (hx i).2 (dTest_iff hb.1 (u := readDProgram n) hf hN (selected hb.2.2 i))

theorem modulus_desc (hb : BinaryDesign p j) (τ : Row) (hroom : Room d h β) :
    DDescription h β (box d h ∩ pricedRegion p j τ .D) := by
  obtain ⟨B,rfl⟩ := fraction_surj β
  have hB : (0:ℝ) ≤ rat B := Rat.cast_nonneg.mpr (hroom.2.1.trans hroom.2.2.1).le
  refine ⟨_,dVector p j B,eligibleD_pi2 p τ,(pr_dVector _ _ _).to_comp,?_,?_⟩
  · intro t
    exact ⟨fun i => (sample_mem hB (dTest p (j i)) _).1,
      fun i => (sample_mem hB (dTest p (j i)) _).2⟩
  ext x
  apply and_congr_right
  intro hx
  have hx' := subpeak_of_box hroom hx
  constructor
  · rintro ⟨s,hs,_,ha,N,hN,hw⟩
    obtain ⟨u,hu,hf⟩ := candidate_of_safe hb.1 hs ha
    obtain ⟨v,hv⟩ := (computes_iff N).mp hN
    let n := Encodable.encode (u,v)
    have he : readDProgram n = (u,v) := Denumerable.ofNat_encode _
    have hn (k) (hk : 1 ≤ k) := (hw k hk).1
    refine ⟨n,by rw [he]; exact ⟨hu,(certified_iff _).mpr ⟨N,hv,hn⟩⟩,?_⟩
    exact (dVector_iff hb hx' (n := n) (f := serial s) (by rw [he]; exact hf)
      (by rw [he]; exact hv) hn).mpr ((serial_modulus hs.legal _ _).mpr hw)
  · rintro ⟨n,⟨hg,hc⟩,hv⟩
    obtain ⟨hr,f,hf,hs⟩ := (eligible_iff hb.1).mp hg
    obtain ⟨N,hN,hn⟩ := (certified_iff _).mp hc
    have hw := (dVector_iff hb hx' hf hN hn).mp hv
    exact ⟨_,⟨_,hr,hs⟩,meets_of_modulus hs.1 (fill_nonneg _ _ (fun i => (hx i).1)) hw,
      coded_computable _ hf.computable,N,hN.computable,hw⟩

end Necessity

end Attainable
end
