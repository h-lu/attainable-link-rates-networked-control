module

public import RateReview.Proofs.Closure

/-! Coordinate pricing at binary peaks. The ambient closure is taken before
restriction to the strict subpeak box (§3.1). -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {X : Kind} {β : ℚ}

def selected (hj : Distinguished p j) (i : Fin d) : Edge p := ⟨j i,hj.2 i⟩

theorem extract_apply (hj : Distinguished p j) (r : Budget p) (i : Fin d) :
    extractRates p j r i = r (selected hj i) := by
  unfold extractRates
  rw [List.getD_eq_getElem _ _ (by simpa using hj.2 i),List.getElem_ofFn]
  rfl

theorem fill_selected (hj : Distinguished p j) (x : Vec d) (i : Fin d) :
    fill p j x (selected hj i) = x i := by
  unfold fill
  split
  · next h => rw [hj.1 (Classical.choose_spec h : j _ = j i)]
  · next h => exact (h ⟨i,rfl⟩).elim

theorem extract_fill (hj : Distinguished p j) (x : Vec d) :
    extractRates p j (fill p j x) = x := by
  funext i
  rw [extract_apply hj,fill_selected hj]

theorem continuous_extract (hj : Distinguished p j) : Continuous (extractRates p j) := by
  apply continuous_pi
  intro i
  simp only [extract_apply hj]
  exact continuous_apply _

theorem continuous_fill (p : Plant) (j : Pricing d) : Continuous (fill p j) := by
  apply continuous_pi
  intro e
  by_cases h : ∃ i, j i = e.val
  · simp only [fill,dite_eq_left h]; exact continuous_apply _
  · simp only [fill,dite_eq_right h]; exact continuous_const

theorem fill_mono (p : Plant) (j : Pricing d) : Monotone (fill p j) := by
  intro x y h e
  unfold fill
  split
  · exact h _
  · exact le_rfl

theorem fill_mix {a b : ℝ} (h : a + b = 1) (p : Plant) (j : Pricing d) (x y : Vec d) :
    fill p j (a • x + b • y) = a • fill p j x + b • fill p j y := by
  funext e
  simp only [fill,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rfl
  · simp [h]

theorem priced_upper (p : Plant) (j : Pricing d) (τ : Row) (X : Kind) :
    IsUpperSet (pricedRegion p j τ X) :=
  fun _ _ h => region_upper p τ X (fill_mono _ _ h)

theorem extract_region (hb : BinaryDesign p j) {r : Budget p} (hr : r ∈ region p τ X) :
    extractRates p j r ∈ pricedRegion p j τ X := by
  obtain ⟨s,hs,hm,hx⟩ := hr
  let r' := fill p j (extractRates p j r)
  have h : ∀ e, r e = r' e ∨ r' e = 1 := by
    intro e
    unfold r' fill
    split
    · next hz =>
      rw [extract_apply hb.2.2]
      left
      exact congrArg r (Fin.ext (Classical.choose_spec hz).symm)
    · exact Or.inr rfl
  have hc := hs.legal.binary_le hb.2.1
  have hm' : Meets s r' := by
    constructor
    · intro e
      rcases h e with he | he
      · exact (hm.1 e).trans_eq he
      · exact zero_le_one.trans_eq he.symm
    · intro e
      rcases h e with he | he
      · exact (hm.2 e).trans_eq he
      · rw [he]
        exact longRate_le_of_length (hs.legal.cost_nonneg e) (hc e) (Nat.succ_pos 0)
          (fun a => average_le (hc e) a (Nat.succ_pos 0))
  refine ⟨s,hs,hm',?_⟩
  change OfKind X s r'
  cases X with
  | A => trivial
  | C | S => exact hx
  | D =>
    obtain ⟨ha,N,hN,hw⟩ := hx
    refine ⟨ha,N,hN,fun k hk => ⟨(hw k hk).1,?_⟩⟩
    intro e a n hn
    rcases h e with he | he
    · rw [← he]
      exact (hw k hk).2 e a n hn
    · rw [he]
      exact (average_le (hc e) a ((hw k hk).1.trans hn)).trans
        (le_add_of_nonneg_right (tolerance_pos k).le)

theorem priced_closure (hb : BinaryDesign p j) (τ : Row) (X : Kind) :
    closure (pricedRegion p j τ X) = fill p j ⁻¹' envelope (means p τ) := by
  rw [← (common_closure p hb.1 τ X).1]
  apply Subset.antisymm ((continuous_fill p j).closure_preimage_subset _)
  intro x hx
  have ht : region p τ X ⊆ extractRates p j ⁻¹' pricedRegion p j τ X := fun _ =>
    extract_region hb
  have he : extractRates p j (fill p j x) ∈ closure (pricedRegion p j τ X) :=
    (continuous_extract hb.2.2).closure_preimage_subset _ (closure_mono ht hx)
  rwa [extract_fill hb.2.2] at he

theorem priced_closure_convex (hb : BinaryDesign p j) (τ : Row) (X : Kind) :
    Convex ℝ (closure (pricedRegion p j τ X)) := by
  rw [priced_closure hb]
  intro x hx y hy a b ha hb' hab
  rw [mem_preimage,fill_mix hab]
  exact envelope_convex _ hx hy ha hb' hab

theorem table_subset_priced (hb : BinaryDesign p j) (τ : Row) (X : Kind) (β : ℚ) :
    tableEnvelope p j τ β ⊆ closure (pricedRegion p j τ X) := by
  refine envelope_min ?_ isClosed_closure (priced_upper _ _ _ _).closure
    (priced_closure_convex hb τ X)
  rintro _ ⟨_,rfl,_,x,hx,h⟩
  apply subset_closure
  exact priced_upper p j τ X (show extractRates p j x ≤ _ from fun i => (h i).le)
    (extract_region hb (means_subset_region hb.1 τ X hx))

theorem rat_fraction (q : ℚ) : ∃ a : Fraction, rat a = q := by
  refine ⟨(q.num,q.den - 1),?_⟩
  have hd := q.den_pos
  simp only [rat,← Nat.cast_add_one, Nat.sub_add_cancel hd, Rat.num_div_den]

theorem fraction_between {x y : ℝ} (h : x < y) : ∃ b : Fraction, x < (rat b : ℝ) ∧ rat b < y := by
  obtain ⟨q,hq,hy⟩ := exists_rat_btwn h
  obtain ⟨b,rfl⟩ := rat_fraction q
  exact ⟨b,hq,hy⟩

theorem priced_means_below (hj : Distinguished p j) {x y : Vec d}
    (hx : x ∈ pricedRegion p j τ X) (h : StrictlyBelow x y) :
    ∃ z ∈ means p τ, StrictlyBelow (extractRates p j z) y := by
  obtain ⟨s,hs,hm,_⟩ := hx
  obtain ⟨q,hr,hq⟩ := hs.rational
  have hu : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ a, average (cost s (selected hj i)) a n < y i := by
    apply eventually_all.mpr
    intro i
    apply eventually_average_lt (hq.1.cost_nonneg _) (hq.1.cost_le _)
    exact (hm.2 _).trans_lt (by rw [fill_selected hj]; exact h i)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and hu).exists
  refine ⟨_,⟨s,q,n,hq.1,hr,hn,hq.2 n,rfl⟩,?_⟩
  intro i
  rw [extract_apply hj]
  exact he i 0

theorem priced_subset_table (hb : BinaryDesign p j) {x : Vec d} (hx : x ∈ subpeak d β)
    (hc : x ∈ closure (pricedRegion p j τ X)) : x ∈ tableEnvelope p j τ β := by
  apply closure_from_above
  intro y hy
  let u : Vec d := fun i => min (y i) β
  have hxu : StrictlyBelow x u := fun i => lt_min (hy i) (hx i).2
  obtain ⟨w,hw,hwu⟩ := below_of_closure hc hxu
  obtain ⟨z,hz,hzu⟩ := priced_means_below hb.2.2 hw hwu
  choose b hl hr using fun i => fraction_between (hzu i)
  refine ⟨point b,subset_convexHull ℝ _ ⟨b,rfl,?_,z,hz,hl⟩,
    fun i => (hr i).le.trans (min_le_left _ _)⟩
  intro i
  refine ⟨?_, (hr i).trans_le (min_le_right _ _)⟩
  have h0 := means_nonneg hz (selected hb.2.2 i)
  have h1 := hl i
  rw [extract_apply hb.2.2] at h1
  exact h0.trans_lt h1

theorem envelope_agreement : EnvelopeAgreement := by
  intro d h β _ p j hb τ X
  exact Subset.antisymm (fun _ hx => ⟨hx.1, priced_subset_table hb hx.1 hx.2⟩)
    (fun _ hx => ⟨hx.1,table_subset_priced hb τ X β hx.2⟩)

end Attainable
end
