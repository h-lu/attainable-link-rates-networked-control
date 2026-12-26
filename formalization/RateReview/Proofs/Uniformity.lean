module

public import RateReview.Proofs.LogDecision
public import RateReview.Proofs.Hierarchy

/-! The two uniformity implications in §11.1, with the landing requirement of F and G.
The algorithm for comparing a supplied basis is independent of plant validity. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

open Effective

/-- The reduction is applied before testing a basis. Thus every call is on a valid
plant of the prescribed shape, even for a negative instance of the source language. -/
theorem BurstLevels.no_basis {P : ℕ} {c : LogCode} {shape : Plant → Prop}
    (h : BurstLevels shape P (.fixed c)) (τ : Row) (X : Kind) :
    ¬ ∃ f : ℕ → BasisCode, Computable f ∧
      ∀ n, Valid (readPlant n) → CommonPeak (readPlant n) P → shape (readPlant n) →
        IsBasis (readPlant n) P (logValue c)
          (burstRegion (readPlant n) τ X (.fixed c)) (f n) := by
  rintro ⟨f,hf,hbasis⟩
  obtain ⟨L,hL,hnot⟩ := hard_burst_language τ X (.fixed c)
  obtain ⟨g,hg,hred⟩ := (h τ X).2 L hL
  let a (n : ℕ) : BasisCode × QueryData :=
    (f n.unpair.1,(plantPart n).links.length,c,pricePart n)
  have ha : Computable a := (hf.comp (.comp .fst .unpair)).pair
    (pr_input_size.to_comp.pair ((Computable.const c).pair pr_pricePart.to_comp))
  apply hnot
  apply (preimage (PrimrecPred.computablePred pr_accepts) (ha.comp hg)).of_eq
  intro n
  obtain ⟨⟨hin,hpeak⟩,hshape,he⟩ := hred n
  have hb := hbasis (g n).unpair.1 hin.1 hpeak hshape
  exact (accepts_iff hb (pricePart (g n))).trans
    ((and_iff_right (show LegalPrices (plantPart (g n)) (pricePart (g n)) from hin.2)).trans he.symm)

theorem VariablePlant.no_uniform {shape : Plant → Prop}
    (h : VariablePlant shape) : NoUniformBases shape := by
  intro P c hP hc _ τ X
  exact (h.2 P c hP hc).no_basis τ X

theorem VariablePlant.below_gap {shape : Plant → Prop}
    (h : VariablePlant shape) (hz : ZeroBases) : BelowGap shape :=
  ⟨small_fixed shape,hz,h.no_uniform⟩

/-- Zero excess reduces to the cost vector and safety of the single first tick.
The same row table suffices for every one of the four protocol classes. -/
theorem zero_iff_first {p : Plant} (hp : Valid p) {τ : Row} {X : Kind} {R : Budget p} :
    R ∈ burstRegion p τ X (.fixed []) ↔
      ∃ (s : Protocol p) (r : ℝ), Legal p s ∧ Radius τ r ∧ SafeThrough p s r 1 ∧
        ∀ e, cost s e 0 ≤ R e := by
  constructor
  · rintro ⟨s,B,⟨_,hb⟩,⟨⟨r,hr,hl,hs⟩,_,_⟩,hw⟩
    have hz : B = 0 := (show B = logValue [] from hb).trans Burst.log_nil
    exact ⟨s,r,hl,hr,hs 1,fun e => by simpa [hz] using hw e 0 1 (by decide)⟩
  · rintro ⟨s,r,hl,hr,h,hc⟩
    have hs := periodic_safe hp (zero_le_one.trans hr.one_le) hl (Nat.succ_pos 0) h
    have hb : Bucket (periodicTable s 1) R 0 := by
      intro e a n _
      rw [add_zero]
      exact blockCost_le (fun i => by simpa [periodic_cost,Nat.mod_one] using hc e) a n
    have hm := hb.meets hs.1 (fun e => (hl.cost_nonneg e 0).trans (hc e))
    exact ⟨_,0,⟨le_rfl,Burst.log_nil.symm⟩,⟨⟨r,hr,hs⟩,hm,
      (periodic_finite hp s (Nat.succ_pos 0)).allKinds hp hs.1 hm X⟩,hb⟩

theorem zero_row_agreement {p : Plant} (hp : Valid p) (τ : Row) (X Y : Kind) :
    burstRegion p τ X (.fixed []) = burstRegion p τ Y (.fixed []) :=
  Set.ext fun _ => (zero_iff_first hp).trans (zero_iff_first hp).symm

end Attainable
end
