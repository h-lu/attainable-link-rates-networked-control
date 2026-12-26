module

public import RateReview.Proofs.Finite.Costs

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


open Denumerable

theorem sigma1_code {α : Type} [Denumerable α] {P : ℕ → Prop} {T : ℕ × α → Prop}
    (hT : PrimrecPred T) (he : ∀ i, P i ↔ ∃ z, T (i,z)) : Sigma1 P := by
  refine ⟨fun t => T (t.1,ofNat α t.2),
    (hT.comp (Primrec.fst.pair ((Primrec.ofNat α).comp .snd))).computablePred,?_⟩
  intro i
  rw [he]
  exact ⟨fun ⟨z,hz⟩ => ⟨Encodable.encode z,by simpa only [ofNat_encode] using hz⟩,
    fun ⟨j,hj⟩ => ⟨ofNat α j,hj⟩⟩

theorem sigma2_code {α : Type} [Denumerable α] {P : ℕ → Prop} {T : ℕ × α × ℕ → Prop}
    (hT : PrimrecPred T) (he : ∀ i, P i ↔ ∃ z, ∀ m, T (i,z,m)) : Sigma2 P := by
  refine ⟨fun t => T (t.1,ofNat α t.2.1,t.2.2),
    (hT.comp (Primrec.fst.pair (((Primrec.ofNat α).comp (.comp .fst .snd)).pair
      (.comp .snd .snd)))).computablePred,?_⟩
  intro i
  rw [he]
  exact ⟨fun ⟨z,hz⟩ => ⟨Encodable.encode z,by simpa only [ofNat_encode] using hz⟩,
    fun ⟨j,hj⟩ => ⟨ofNat α j,hj⟩⟩

theorem ordinary_nominal : OrdinaryUpper .base .S := by
  let T (t : ℕ × Loop × ℕ) :=
    Input t.1 ∧ passes t.1 t.2.1 ∧ nominal (plantPart t.1) (t.2.1.1,t.2.2)
  have h : PrimrecPred T := by unfold T; fun_prop
  apply sigma2_code h
  intro i
  simp only [T,forall_and,forall_const,exists_and_left]
  refine and_congr_right fun hi => ?_
  rw [ordinary_device hi]
  exact exists_congr fun _ => and_congr_right fun _ => (nominal_iff hi.1).symm

theorem ordinary_reserve : OrdinaryUpper .reserve .S := by
  let T (t : ℕ × Loop × Verification) :=
    Input t.1 ∧ passes t.1 t.2.1 ∧ cert (plantPart t.1) (t.2.1.1,t.2.2)
  have h : PrimrecPred T := by unfold T; fun_prop
  apply sigma1_code h
  intro i
  rw [Prod.exists]
  simp only [T,exists_and_left]
  refine and_congr_right fun hi => ?_
  rw [ordinary_device hi]
  simp only [cert_iff hi.1]

theorem burst_nominal (P : ℕ) (b : Excess) : BurstUpper .base .S b P := by
  let T (t : ℕ × (Loop × LogCode) × ℕ) :=
    domain P t.1 ∧ allowedCode b t.2.1.2 ∧ passesCap t.1 t.2.1 ∧
    nominal (plantPart t.1) (t.2.1.1.1,t.2.2)
  have h : PrimrecPred T := by unfold T; fun_prop
  apply sigma2_code h
  intro i
  simp only [T,forall_and,forall_const,exists_and_left]
  refine and_congr_right fun hi => ?_
  rw [burst_device hi.1]
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => (nominal_iff hi.1.1).symm

theorem burst_reserve (P : ℕ) (b : Excess) : BurstUpper .reserve .S b P := by
  let T (t : ℕ × (Loop × LogCode) × Verification) :=
    domain P t.1 ∧ allowedCode b t.2.1.2 ∧ passesCap t.1 t.2.1 ∧
    cert (plantPart t.1) (t.2.1.1.1,t.2.2)
  have h : PrimrecPred T := by unfold T; fun_prop
  apply sigma1_code h
  intro i
  rw [Prod.exists]
  simp only [T,exists_and_left]
  refine and_congr_right fun hi => ?_
  rw [burst_device hi.1]
  simp only [cert_iff hi.1.1]


end Automata

open Effective Automata

theorem ordinary_upper (τ : Row) (X : Kind) :
    ordinaryLevel τ X (fun n => Input n ∧ FeasibleInput τ X n) := by
  cases X with
  | A => exact ordinary_A τ
  | C => exact ordinary_C τ
  | D => exact ordinary_D τ
  | S =>
    cases τ
    · exact ordinary_nominal
    · exact ordinary_reserve

theorem burst_upper (P : ℕ) (τ : Row) (X : Kind) (b : Excess) :
    burstLevel b τ X (fun n => (Input n ∧ CommonPeak (plantPart n) P) ∧
      inputRate n ∈ burstRegion (plantPart n) τ X b) := by
  cases X with
  | A => exact burst_A P τ b
  | C => exact burst_C P τ b
  | D => exact burst_D P τ b
  | S =>
    cases τ
    · exact burst_nominal P b
    · exact burst_reserve P b


end Attainable
end
