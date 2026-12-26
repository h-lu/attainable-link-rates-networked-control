module

public import RateReview.Proofs.Transfer.Line

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Transfer
open Effective


variable {p : Plant} {shape : Plant → Prop} {P : ℕ} {c : LogCode}
  {j : Pricing 4} {b : Edge p → ℚ} {T : ℚ}

theorem indexed (j : Pricing 4) (hb : 0 ≤ b) (T : ℚ) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, parameter i ∈ Icc (0:ℝ) (T:ℝ) →
      plantPart (f i) = p ∧ (Valid p → Input (f i)) ∧
      ∀ τ X c, indexPrices p j b T (parameter i) ∈ burstRegion p τ X c ↔
        inputRate (f i) ∈ burstRegion (plantPart (f i)) τ X c := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) (T:ℝ)) : 0 ≤ indexPrices p j b T t := by
    intro e
    change (0 : ℝ) ≤ _
    unfold indexPrices symmetricPrices
    split
    · split
      · exact ht.1
      · exact sub_nonneg.mpr ht.2
    · exact Rat.cast_nonneg.mpr (hb _)
  have ha (e : Edge p) : ∃ x y : ℚ, ∀ t,
      indexPrices p j b T t e = (x : ℝ) + (y : ℝ) * t := by
    unfold indexPrices symmetricPrices
    split
    · split
      · exact ⟨0,1,fun t => by simp⟩
      · exact ⟨T,-1,fun t => by simp [sub_eq_add_neg]⟩
    · exact ⟨b e,0,fun t => by simp⟩
  obtain ⟨f,hf,he⟩ := code_line h ha
  exact ⟨f,hf,fun i hi => ⟨(he i).1,(he i).2.1 hi,fun τ X c => ((he i).2.2.2 τ X c).symm⟩⟩

theorem index_margins (hj : Distinguished p j) (b : Edge p → ℚ) (T : ℚ) (t : ℝ) :
    Margins (extractRates p j (indexPrices p j b T t)) T := by
  have he : extractRates p j (indexPrices p j b T t) = symmetricPrices t (T-t) := by
    funext i
    rw [extract_apply hj,indexPrices]
    split
    · next h => rw [hj.1 (Classical.choose_spec h : j _ = j i)]
    · next h => exact (h ⟨i,rfl⟩).elim
  rw [he]
  simpa using margins_symmetric t (T-t)

theorem index_upper (hp : Valid p) (hk : CommonPeak p P)
    (j : Pricing 4) (hb : 0 ≤ b) (T : ℚ) (τ : Row) (X : Kind) (c : Excess) :
    burstLevel c τ X (fun i => parameter i ∈ Icc (0:ℝ) (T:ℝ) ∧
      indexPrices p j b T (parameter i) ∈ burstRegion p τ X c) := by
  obtain ⟨f,hf,he⟩ := indexed j hb T
  have h : ComputablePred (fun i => parameter i ∈ Icc (0:ℝ) (T:ℝ)) :=
    (pr_in_interval 0 T).computablePred.of_eq fun _ => by simp
  apply Stable.reduce (stable_burst c τ X) (burst_upper P τ X c) h hf
  intro n hn
  obtain ⟨he',hi,h'⟩ := he _ hn
  have hpeak : CommonPeak (plantPart (f n)) P := by rwa [he']
  exact (h' τ X c).trans (and_iff_right ⟨hi hp,hpeak⟩).symm

theorem fixed_levels (h : FixedBurstPlant shape P c) : BurstLevels shape P (.fixed c) := by
  obtain ⟨p,j,b,T,hp,hk,hs,_,hb,_,_,hc⟩ := h
  obtain ⟨f,hf,he⟩ := indexed j hb T
  intro τ X
  refine ⟨burst_upper _ _ _ _,fun L hL => ?_⟩
  obtain ⟨g,hg,hg'⟩ := (hc τ X).2 L hL
  refine ⟨_,hf.comp hg,fun n => ?_⟩
  obtain ⟨hn,_,hn'⟩ := hg' n
  obtain ⟨he',hi,h'⟩ := he _ hn
  exact ⟨⟨hi hp,(congrArg (fun q => CommonPeak q P) he').mpr hk⟩,
    (congrArg shape he').mpr hs,hn'.trans (h' _ _ _)⟩

def fullCode (p : Plant) (n : ℕ) := joint p (Denumerable.ofNat (List Fraction) n)

theorem full_computable (p : Plant) : Computable (fullCode p) :=
  (pr_joint.comp ((Primrec.const p).pair (Primrec.ofNat _))).to_comp

theorem full_upper (hp : Valid p) (hk : CommonPeak p P) (τ : Row) (X : Kind) (c : Excess) :
    burstLevel c τ X (fun n => LegalPrices p (Denumerable.ofNat (List Fraction) n) ∧
      prices p (Denumerable.ofNat (List Fraction) n) ∈ burstRegion p τ X c) := by
  have hv : ComputablePred fun n => LegalPrices p (Denumerable.ofNat (List Fraction) n) :=
    (preimage pr_input.computablePred (full_computable p)).of_eq fun _ => by
      rw [fullCode,joint_input,and_iff_right hp]
  apply Stable.reduce (stable_burst c τ X) (burst_upper P τ X c) hv (full_computable p)
  intro n hn
  rw [fullCode,joint_burst,joint_plant,joint_input]
  exact (and_iff_right ⟨⟨hp,hn⟩,hk⟩).symm

theorem finite_levels (h : FiniteBurstPlant shape P) : BurstLevels shape P .someFinite := by
  obtain ⟨p,hp,hk,hs,hh⟩ := h
  intro τ X
  refine ⟨burst_upper _ _ _ _,fun L hL => ?_⟩
  obtain ⟨g,hg,hg'⟩ := (hh τ X).2 L hL
  refine ⟨fun n => fullCode p (g n),(full_computable p).comp hg,fun n => ?_⟩
  obtain ⟨hn,_,hn'⟩ := hg' n
  dsimp only
  rw [fullCode,joint_burst,joint_plant,joint_input]
  exact ⟨⟨⟨hp,hn⟩,hk⟩,hs,hn'⟩

def Low (shape : Plant → Prop) :=
  ∀ (P : ℕ) (c : LogCode), 2 ≤ P → 0 < logValue c → logValue c < gap P →
    BurstLevels shape P (.fixed c)

def High (shape : Plant → Prop) :=
  ∀ P : ℕ, 2 ≤ P →
    (∀ c : LogCode, 0 ≤ logValue c → gap P ≤ logValue c → FixedBurstPlant shape P c) ∧
    FiniteBurstPlant shape P

theorem high_levels (h : High shape) : AtGapOrFinite shape := by
  intro P hP
  obtain ⟨hc,hf⟩ := h P hP
  exact ⟨fun c h₀ hgap => ⟨fixed_levels (hc c h₀ hgap),hc c h₀ hgap⟩,finite_levels hf,hf⟩

theorem variable_levels (hl : Low shape) (hh : High shape) : VariablePlant shape := by
  refine ⟨zero_decision,fun P c hP hc => ?_⟩
  rcases lt_or_ge (logValue c) (gap P) with h | h
  · exact hl P c hP hc h
  · exact fixed_levels ((hh P hP).1 c hc.le h)

end Transfer

end Attainable
end
