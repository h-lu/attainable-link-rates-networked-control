module

public import RateReview.Proofs.Range.Generation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


open Nat.Partrec

theorem halts_index {α : Type} [Denumerable α] {P : α → Prop} (hP : REPred P) :
    ∃ m : α → ℕ, Primrec m ∧ ∀ a, NeverHalts (m a) ↔ ¬P a := by
  let g (n : ℕ) := Denumerable.ofNat α n.unpair.1
  have hg : Primrec g := (Primrec.ofNat _).comp (.comp .fst Primrec.unpair)
  unfold REPred at hP
  have h : Partrec (fun n => (Part.assert (P (g n)) fun _ => Part.some ()).map
      (fun _ => (0:ℕ))) := (hP.comp hg.to_comp).map (Computable.const 0).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨fun a => Encodable.encode (Code.curry c (Encodable.encode a)),
    Primrec.encode.comp (Code.primrec₂_curry.comp (.const _) .encode),fun a => ?_⟩
  simp [NeverHalts,Code.eval_curry,hc,g,Nat.unpair_pair,Part.assert]

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

variable {s : Protocol p} {x : Vec d}

theorem fill_nonneg (p : Plant) (j : Pricing d) (hx : 0 ≤ x) : 0 ≤ fill p j x := by
  intro e
  unfold fill
  split
  · exact hx _
  · exact zero_le_one

theorem meets_iff (hb : BinaryDesign p j) (hl : Legal p s) (hx : 0 ≤ x) :
    Meets s (fill p j x) ↔ ∀ i, longRate (cost s (selected hb.2.2 i)) ≤ x i := by
  constructor
  · intro hm i
    exact (hm.2 _).trans_eq (fill_selected hb.2.2 x i)
  · intro h
    refine ⟨fill_nonneg p j hx,fun e => ?_⟩
    unfold fill
    split
    · next he =>
      have h' := h (Classical.choose he)
      rwa [show selected hb.2.2 (Classical.choose he) = e from
        Fin.ext (Classical.choose_spec he)] at h'
    · exact longRate_le_of_length (hl.cost_nonneg e) (hl.binary_le hb.2.1 e)
        (Nat.succ_pos 0) (fun a => average_le (hl.binary_le hb.2.1 e) a (Nat.succ_pos 0))

theorem binary_rational (hl : Legal p s) (hc : CommonPeak p 2) (e : Edge p) (a n : ℕ) :
    ∃ r : Fraction, (rat r : ℝ) = average (cost s e) a n := by
  have he (t : ℕ) : ∃ q : ℚ, (q : ℝ) = cost s e t := by
    have h := hl.1 e t
    rw [hc.2 e] at h
    rcases (show s.clock e t = 1 ∨ s.clock e t = 2 by omega) with ht | ht
    · exact ⟨0,by simp [cost,ht,Real.logb]⟩
    · exact ⟨1,by simp [cost,ht,Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']⟩
  choose q hq using he
  obtain ⟨r,hr⟩ := fraction_surj ((∑ t ∈ Finset.range n, q (a+t)) / n)
  exact ⟨r,by simp [hr,hq,average,blockCost]⟩

def periodBasis (p : Plant) (j : Pricing d) (t : RatVec d × Loop) : Prop :=
  repeats p t.2 ∧ ∀ i,
    let a := oneLog (mulF (get i t.1) (natF t.2.2.2))
    let b := bill p (t.2.1,j i,t.2.2)
    under a b ∧ under b a

theorem pr_periodBasis (p : Plant) (j : Pricing d) : PrimrecPred (periodBasis p j) := by
  unfold periodBasis
  dsimp only
  refine PrimrecPred.and (by fun_prop) ?_
  apply pr_forall_fin
  intro i
  fun_prop

theorem periodBasis_iff (hb : BinaryDesign p j) (q : RatVec d) (z : Loop) :
    periodBasis p j (q,z) ↔ repeats p z ∧ ∀ i, point q i =
      longRate (cost (protocol p z.1) (selected hb.2.2 i)) := by
  obtain ⟨D,a,m⟩ := z
  apply and_congr_right
  intro h
  apply forall_congr'
  intro i
  dsimp only [get]
  rw [under,under,← le_antisymm_iff,oneLog_val,rat_mulF,Rat.cast_mul,natF_val,
    h.rate hb.1,average,eq_div_iff (Nat.cast_pos.mpr h.1 : (0 : ℝ) < m).ne',
    ← bill_eq hb.1]
  rfl

def listItem (p : Plant) (j : Pricing d) (h : ℚ) (t : RatVec d × Loop) : Prop :=
  point t.1 ∈ box d h ∧ periodBasis p j t

theorem pr_listItem (p : Plant) (j : Pricing d) (h : ℚ) : PrimrecPred (listItem p j h) :=
  ((pr_in_box d h).comp .fst).and (pr_periodBasis p j)

theorem finite_iff (hb : BinaryDesign p j) (hx : x ∈ box d h) :
    x ∈ pricedRegion p j τ .S ↔ ∃ q z, listItem p j h (q,z) ∧
      Safe p τ (protocol p z.1) ∧ point q ≤ x := by
  have h0 : 0 ≤ x := fun i => (hx i).1
  constructor
  · rintro ⟨s,⟨r,hr,hs⟩,hm,hk⟩
    obtain ⟨D,hD⟩ := complete hb.1 hk hs.1
    obtain ⟨a,m,ht⟩ := repeats_exists p D
    have hl := legal p D hb.1
    choose q hq using fun i => binary_rational hl hb.2.1 (selected hb.2.2 i) a m
    have he (i) : point q i = longRate (cost (protocol p D) (selected hb.2.2 i)) :=
      (hq i).trans (ht.rate hb.1 _).symm
    have hle : point q ≤ x := fun i => (he i).trans_le
      (((meets_iff hb hl h0).mp (hD.meets hm)) i)
    refine ⟨q,(D,a,m),⟨?_,(periodBasis_iff hb _ _).mpr ⟨ht,he⟩⟩,
      ⟨r,hr,hD.safe hb.1 hs⟩,hle⟩
    exact fun i => ⟨(longRate_nonneg (hl.cost_nonneg _) (hl.cost_le _)).trans_eq (he i).symm,
      (hle i).trans (hx i).2⟩
  · rintro ⟨q,z,⟨_,hi⟩,hs,hq⟩
    have he := ((periodBasis_iff hb _ _).mp hi).2
    exact ⟨_,hs,(meets_iff hb hs.legal h0).mpr (fun i => (he i).symm.trans_le (hq i)),
      finite _ _⟩

theorem reserve_list (hb : BinaryDesign p j) (h : ℚ) :
    ReserveList h (box d h ∩ pricedRegion p j .reserve .S) := by
  let P (t : RatVec d × Loop × Verification) :=
    listItem p j h (t.1,t.2.1) ∧ cert p (t.2.1.1,t.2.2)
  have hP : PrimrecPred P := ((pr_listItem p j h).comp (by fun_prop)).and (by fun_prop)
  refine ⟨_,re_exists hP.computablePred,?_,?_⟩
  · rintro q ⟨z,hz⟩
    exact hz.1.1
  ext x
  apply and_congr_right
  intro hx
  rw [finite_iff hb hx]
  constructor
  · rintro ⟨q,z,hi,hs,hq⟩
    obtain ⟨w,hw⟩ := (cert_iff hb.1).mpr hs
    exact ⟨q,⟨(z,w),hi,hw⟩,hq⟩
  · rintro ⟨q,⟨⟨z,w⟩,hi,hw⟩,hq⟩
    exact ⟨q,z,hi,(cert_iff hb.1).mp ⟨w,hw⟩,hq⟩

theorem nominal_list (hb : BinaryDesign p j) (h : ℚ) {D : RangeData d}
    (hs : box d h ∩ pricedRegion p j .base .S = D.U .S) : NominalList h D false := by
  obtain ⟨m,hm,hcode⟩ := halts_index (re_exists ((pr_nominal.comp
    ((Primrec.const p).pair Primrec.id)).not.computablePred))
  let P (t : (RatVec d × ℕ) × Loop) := listItem p j h (t.1.1,t.2) ∧ t.1.2 = m t.2.1
  have hP : PrimrecPred P := ((pr_listItem p j h).comp (by fun_prop)).and (by fun_prop)
  have he (z : Devices) : NeverHalts (m z) ↔ Safe p .base (protocol p z) := by
    simp only [hcode,not_exists,not_not,id_eq,nominal_iff hb.1]
  refine ⟨_,re_exists hP.computablePred,?_,?_⟩
  · rintro t ⟨z,hz⟩
    exact ⟨hz.1.1,by simp⟩
  rw [← hs]
  ext x
  apply and_congr_right
  intro hx
  rw [finite_iff hb hx]
  constructor
  · rintro ⟨q,z,hi,hs,hq⟩
    exact ⟨(q,m z.1),⟨z,hi,rfl⟩,(he _).mpr hs,hq⟩
  · rintro ⟨⟨q,v⟩,⟨z,hi,hv⟩,hnh,hq⟩
    change v = m z.1 at hv
    exact ⟨q,z,hi,(he _).mp (hv ▸ hnh),hq⟩

end Necessity

end Attainable
end
