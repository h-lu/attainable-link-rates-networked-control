module

public import RateReview.Proofs.LogArithmetic
public import RateReview.Proofs.Basis

/-! Primitive recursive comparison of variable log codes, entries and finite bases.
The reduction to integers respects every representation of a price. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective

open Primrec

theorem pr_plus : Primrec₂ plus := by
  let a := @Prod.fst ℕ (ℕ × ℕ)
  let b (v : Powers) := v.2.1
  let k (v : Powers) := v.2.2
  have ha : Primrec a := fst
  have hb : Primrec b := fst.comp snd
  have hk : Primrec k := snd.comp snd
  have aux {f : Powers → ℕ} (hf : Primrec f) :
      Primrec (fun w : Powers × Powers => f w.1 ^ k w.2 * f w.2 ^ k w.1) :=
    nat_mul.comp (pr_pow.comp (hf.comp fst) (hk.comp snd))
      (pr_pow.comp (hf.comp snd) (hk.comp fst))
  exact (aux ha).pair ((aux hb).pair (nat_mul.comp (hk.comp fst) (hk.comp snd)))

theorem pr_minus : Primrec minus :=
  (fst.comp snd).pair (fst.pair (snd.comp snd))

theorem pr_scale : Primrec₂ scale := by
  have hv : Primrec (fun z : Fraction × Powers => z.1.1.toNat) := pr_pos.comp (fst.comp fst)
  have hw : Primrec (fun z : Fraction × Powers => (-z.1.1).toNat) := pr_neg.comp (fst.comp fst)
  have ha : Primrec (fun z : Fraction × Powers => z.2.1) := fst.comp snd
  have hb : Primrec (fun z : Fraction × Powers => z.2.2.1) := fst.comp (snd.comp snd)
  exact (nat_mul.comp (pr_pow.comp ha hv) (pr_pow.comp hb hw)).pair
    ((nat_mul.comp (pr_pow.comp hb hv) (pr_pow.comp ha hw)).pair
      (nat_mul.comp (succ.comp (snd.comp fst)) (snd.comp (snd.comp snd))))

theorem pr_term : Primrec term :=
  pr_scale.comp fst ((succ.comp snd).pair (const (1,1)))

theorem pr_powers : Primrec powers :=
  list_foldr (h := fun _ z => plus (term z.1) z.2) Primrec.id (.const _)
    (pr_plus.comp (pr_term.comp (fst.comp snd)) (snd.comp snd)).to₂

theorem pr_fraction : Primrec fraction := pr_scale.comp Primrec.id (.const (2,1,1))

theorem pr_entry : Primrec₂ entry :=
  pr_plus.comp (pr_scale.comp (fst.comp snd) (pr_powers.comp fst))
    (pr_powers.comp (snd.comp snd))

theorem pr_compare : PrimrecRel compare := by
  have h : Primrec (fun z : Powers × Powers => plus z.1 (minus z.2)) :=
    pr_plus.comp fst (pr_minus.comp snd)
  exact nat_le.comp (fst.comp h) (fst.comp (snd.comp h))

theorem pr_log_le : PrimrecRel (fun b c : LogCode => logValue b ≤ logValue c) :=
  (pr_compare.comp (pr_powers.comp fst) (pr_powers.comp snd)).of_eq
    fun z => (Represents.powers z.1).le (Represents.powers z.2)

theorem pr_fraction_le : PrimrecRel (fun a b : Fraction => rat a ≤ rat b) := by
  apply (pr_compare.comp (pr_fraction.comp fst) (pr_fraction.comp snd)).of_eq
  intro z
  exact ((Represents.fraction z.1).le (Represents.fraction z.2)).trans Rat.cast_le

theorem pr_nonneg : PrimrecPred (fun a : Fraction => (0 : ℝ) ≤ rat a) :=
  (pr_compare.comp (.const (1,1,1)) pr_fraction).of_eq
    fun q => Represents.zero.le (Represents.fraction q)

abbrev QueryData := ℕ × LogCode × List Fraction

def priceTest (i : ℕ) (q : QueryData) : Prop :=
  (0 : ℝ) ≤ rat (q.2.2.getD i (0,0))

def rowTest (i : ℕ) (z : List BaseEntry × QueryData) : Prop :=
  Burst.value (logValue z.2.2.1) (z.1.getD i ((0,0),[])) ≤ (rat (z.2.2.2.getD i (0,0)) : ℝ)

def covers (l : List BaseEntry) (q : QueryData) : Prop :=
  ∀ i ∈ List.range q.1, rowTest i (l,q)

def accepts (F : BasisCode) (q : QueryData) : Prop :=
  q.2.2.length = q.1 ∧ (∀ i ∈ List.range q.1, priceTest i q) ∧ ∃ l ∈ F, covers l q

theorem pr_priceTest : PrimrecRel priceTest :=
  pr_nonneg.comp ((list_getD _).comp (snd.comp (snd.comp snd)) fst)

theorem pr_rowTest : PrimrecRel rowTest := by
  have hrow : Primrec (fun z : ℕ × List BaseEntry × QueryData => z.2.1.getD z.1 ((0,0),[])) :=
    (list_getD _).comp (fst.comp snd) fst
  have hq : Primrec (fun z : ℕ × List BaseEntry × QueryData => z.2.2) := snd.comp snd
  have hb := (list_getD (0,0)).comp (snd.comp (snd.comp hq)) fst
  have he := pr_entry.comp (fst.comp (snd.comp hq)) hrow
  exact (pr_compare.comp he (pr_fraction.comp hb)).of_eq
    fun z => (Represents.entry _ _).le (Represents.fraction _)

theorem pr_covers : PrimrecRel covers :=
  pr_rowTest.forall_mem_list.comp (list_range.comp (fst.comp snd)) Primrec.id

theorem pr_accepts : PrimrecRel accepts :=
  (Primrec.eq.comp (list_length.comp (snd.comp (snd.comp snd))) (fst.comp snd)).and
    ((pr_priceTest.forall_mem_list.comp (list_range.comp (fst.comp snd)) snd).and
      (pr_covers.exists_mem_list.comp fst snd))

theorem accepts_iff {p : Plant} {P : ℕ} {U : Set (Budget p)} {c : LogCode}
    {F : BasisCode} (h : IsBasis p P (logValue c) U F) (b : List Fraction) :
    accepts F (p.links.length,c,b) ↔ LegalPrices p b ∧ prices p b ∈ U := by
  rw [Burst.basis_iff h]
  have hpr : (∀ i ∈ List.range p.links.length, priceTest i (p.links.length,c,b)) ↔
      0 ≤ prices p b :=
    ⟨fun hh e => hh e.val (List.mem_range.mpr e.isLt),
      fun hh i hi => hh ⟨i,List.mem_range.mp hi⟩⟩
  have hrow (l : List BaseEntry) : covers l (p.links.length,c,b) ↔
      baseVector p (logValue c) l ≤ prices p b :=
    ⟨fun hh e => hh e.val (List.mem_range.mpr e.isLt),
      fun hh i hi => hh ⟨i,List.mem_range.mp hi⟩⟩
  simp only [accepts,LegalPrices,hpr,hrow,and_assoc]

theorem basis_decidable {p : Plant} {P : ℕ} {U : Set (Budget p)} {c : LogCode}
    {F : BasisCode} (h : IsBasis p P (logValue c) U F) :
    ComputablePred (fun b : List Fraction => LegalPrices p b ∧ prices p b ∈ U) :=
  ((pr_accepts.comp (const F) ((const p.links.length).pair ((const c).pair Primrec.id))).of_eq
    (accepts_iff h)).computablePred

end Effective

/-- The entire fixed-plant clause of F(1), uniformly in the optional shape constraint. -/
theorem small_fixed (shape : Plant → Prop) : SmallFixed shape := by
  intro P c _ hB hg p _ hp _ τ X
  obtain ⟨F,h⟩ := Burst.small_basis hp hB hg τ X
  exact ⟨Burst.basis_closed h,⟨F,h⟩,Effective.basis_decidable h⟩

end Attainable
end
