module

public import RateReview.Proofs.Transfer.Graph
public import RateReview.Proofs.Range.Generation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Transfer
open Effective


open QE Necessity

variable {p : Plant} {shape : Plant → Prop} {τ : Row} {X : Kind}

theorem code_line {b : ℝ → Budget p} {S : Set ℝ} (hb : ∀ t ∈ S, 0 ≤ b t)
    (ha : ∀ e, ∃ x y : ℚ, ∀ t, b t e = (x : ℝ) + (y : ℝ) * t) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, plantPart (f i) = p ∧
      (parameter i ∈ S → Valid p → Input (f i)) ∧
      (∀ τ X, FeasibleInput τ X (f i) ↔ b (parameter i) ∈ region p τ X) ∧
      ∀ τ X c, inputRate (f i) ∈ burstRegion (plantPart (f i)) τ X c ↔
        b (parameter i) ∈ burstRegion p τ X c := by
  choose x y hxy using ha
  choose a ha using (fun e => rat_fraction (x e))
  choose d hd using (fun e => rat_fraction (y e))
  let l (i : ℕ) := List.ofFn fun e => addF (a e) (mulF (d e) (Denumerable.ofNat Fraction i))
  have hl : Primrec l := Primrec.list_ofFn (f := fun (e : Edge p) (i : ℕ) =>
    addF (a e) (mulF (d e) (Denumerable.ofNat Fraction i))) fun e => by fun_prop
  have he (i : ℕ) : prices p (l i) = b (parameter i) := by
    funext e
    rw [prices,hxy,show (l i).getD e.val (0,0) = _ from getD_ofFn _ _ e]
    simp only [rat_addF,rat_mulF,ha,hd,Rat.cast_add,Rat.cast_mul,parameter]
  refine ⟨fun i => joint p (l i),(pr_joint.comp ((Primrec.const p).pair hl)).to_comp,fun i =>
    ⟨joint_plant _ _,fun hi hp => ?_,fun τ X => ?_,fun τ X c => ?_⟩⟩
  · rw [joint_input,LegalPrices,he]
    exact ⟨hp,by simp [l],hb _ hi⟩
  · rw [joint_feasible,he]
  · rw [joint_burst,he]

theorem pr_in_interval (a b : ℚ) : PrimrecPred (fun n => parameter n ∈ Icc (a:ℝ) (b:ℝ)) := by
  obtain ⟨x,rfl⟩ := rat_fraction a
  obtain ⟨y,rfl⟩ := rat_fraction b
  exact (pr_rat_le.comp ((Primrec.const x).pair (Primrec.ofNat _))).and
    (pr_rat_le.comp ((Primrec.ofNat _).pair (.const y)))

theorem pr_segment : PrimrecPred (fun n => parameter n ∈ Attainable.segment) :=
  (pr_in_interval (1/4) (3/4)).of_eq fun _ => by norm_num [Attainable.segment]

theorem margins_symmetric (a b : ℝ) : Margins (symmetricPrices a b) (a+b) := by
  norm_num [Margins,symmetricPrices,add_comm]

theorem allocation_margins (t : ℝ) : Margins (allocation t) (3/2) := by
  norm_num [Margins,allocation,phi,split,symmetricPrices]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem allocated (p : Plant) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, parameter i ∈ Attainable.segment →
      plantPart (f i) = p ∧ (Valid p → Input (f i)) ∧
      ∀ τ X, parameter i ∈ sectionSet p τ X ↔ FeasibleInput τ X (f i) := by
  have h (t : ℝ) (ht : t ∈ Attainable.segment) : 0 ≤ fill p (firstEdges 4) (allocation t) := by
    obtain ⟨ht,ht'⟩ := ht
    intro e
    change (0 : ℝ) ≤ _
    unfold fill allocation phi split symmetricPrices
    split
    · split <;> linarith
    · norm_num
  have ha (e : Edge p) : ∃ x y : ℚ, ∀ t,
      fill p (firstEdges 4) (allocation t) e = (x : ℝ) + (y : ℝ) * t := by
    unfold fill allocation phi split symmetricPrices
    split
    · split
      · exact ⟨1/2,1/2,fun t => by push_cast; ring⟩
      · exact ⟨1,-1/2,fun t => by push_cast; ring⟩
    · exact ⟨1,0,fun t => by simp⟩
  obtain ⟨f,hf,he⟩ := code_line (b := fun t => fill p (firstEdges 4) (allocation t)) h ha
  refine ⟨f,hf,fun i hi => ⟨(he i).1,(he i).2.1 hi,fun τ X => ?_⟩⟩
  rw [(he i).2.2.1]
  exact and_iff_right hi

theorem line_upper (hp : Valid p) (τ : Row) (X : Kind) :
    ordinaryLevel τ X (fun n => parameter n ∈ Attainable.segment ∧ parameter n ∈ sectionSet p τ X) := by
  obtain ⟨f,hf,he⟩ := allocated p
  apply Stable.reduce (stable_ordinary τ X) (ordinary_upper τ X) pr_segment.computablePred hf
  intro n hn
  obtain ⟨_,hi,h⟩ := he n hn
  exact (h τ X).trans (and_iff_right (hi hp)).symm

theorem ordinary_shape (h : FourLinks shape) (τ : Row) (X : Kind) :
    CompleteWith (ordinaryLevel τ X) Input (FeasibleInput τ X)
      (fun n => shape (plantPart n)) := by
  obtain ⟨p,hp,hl⟩ := h.2.1
  obtain ⟨f,hf,he⟩ := allocated p
  refine ⟨ordinary_upper τ X,?_⟩
  intro P hP
  obtain ⟨g,hg,hg'⟩ := (hl τ X).2 P hP
  refine ⟨_,hf.comp hg,fun n => ?_⟩
  obtain ⟨hn,_,hn'⟩ := hg' n
  obtain ⟨he',hi,h'⟩ := he _ hn
  exact ⟨hi hp.1,(congrArg shape he').mpr hp.2.2.2.2.1,hn'.trans (h' _ _)⟩

theorem ordinary_all (h : FourLinks shape) (τ : Row) (X : Kind) :
    CompleteOn (ordinaryLevel τ X) Input (FeasibleInput τ X) := by
  refine ⟨ordinary_upper τ X,fun P hP => ?_⟩
  obtain ⟨f,hf,h'⟩ := (ordinary_shape h τ X).2 P hP
  exact ⟨f,hf,fun n => ⟨(h' n).1,trivial,(h' n).2.2⟩⟩

end Transfer

end Attainable
end
