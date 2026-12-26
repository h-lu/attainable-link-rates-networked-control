module

public import RateReview.Proofs.Tables
public import Mathlib.Topology.Algebra.Order.UpperLower
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-! The ambient common closure and the strict budget criterion, Corollary 2.5.
In particular, all quantifiers over empty edge sets retain their usual meanings. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

section General
variable {d : ℕ} {S : Set (Vec d)} {x : Vec d}

theorem upward_upper (S : Set (Vec d)) : IsUpperSet (upward S) := by
  rintro x y hxy ⟨z,hz,hzx⟩
  exact ⟨z,hz,hzx.trans hxy⟩

theorem envelope_upper (S : Set (Vec d)) : IsUpperSet (envelope S) :=
  (upward_upper _).closure

theorem upward_convex (h : Convex ℝ S) : Convex ℝ (upward S) := by
  rintro x ⟨x',hx,hxx⟩ y ⟨y',hy,hyy⟩ a b ha hb hab
  refine ⟨a • x' + b • y',h hx hy ha hb hab,?_⟩
  intro i
  exact add_le_add (mul_le_mul_of_nonneg_left (hxx i) ha) (mul_le_mul_of_nonneg_left (hyy i) hb)

theorem envelope_convex (S : Set (Vec d)) : Convex ℝ (envelope S) :=
  (upward_convex (convex_convexHull ℝ S)).closure

theorem envelope_contains (S : Set (Vec d)) : S ⊆ envelope S :=
  fun y hy => subset_closure ⟨y,subset_convexHull ℝ _ hy,le_rfl⟩

theorem envelope_min {U : Set (Vec d)} (hs : S ⊆ U)
    (hc : IsClosed U) (hu : IsUpperSet U) (hv : Convex ℝ U) : envelope S ⊆ U := by
  refine closure_minimal ?_ hc
  rintro x ⟨y,hy,hxy⟩
  exact hu hxy (convexHull_min hs hv hy)

theorem envelope_mono {U : Set (Vec d)} (hs : S ⊆ U) : envelope S ⊆ envelope U :=
  envelope_min (hs.trans (envelope_contains _)) isClosed_closure (envelope_upper _) (envelope_convex _)

theorem closure_from_above (h : ∀ y, StrictlyBelow x y → y ∈ S) : x ∈ closure S := by
  let f (a : ℝ) : Vec d := fun i => x i + a
  have hc : Continuous f := continuous_pi fun _ => continuous_const.add continuous_id
  have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have hs : Ioi 0 ⊆ f ⁻¹' S := fun a ha => h _ (fun i => lt_add_of_pos_right _ ha)
  have hm : f 0 ∈ closure S := hc.closure_preimage_subset S (closure_mono hs h0)
  simpa [f] using hm

theorem below_of_closure {y : Vec d} (hx : x ∈ closure S) (h : StrictlyBelow x y) :
    ∃ z ∈ S, StrictlyBelow z y := by
  have ho : IsOpen (⋂ i, {z : Vec d | z i < y i}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨z,hz,hS⟩ := mem_closure_iff.mp hx _ ho (mem_iInter.mpr h)
  exact ⟨z,hS,mem_iInter.mp hz⟩

theorem closure_convex_of_rat (h : ∀ x ∈ S, ∀ y ∈ S, ∀ q : ℚ,
    (q : ℝ) ∈ Ioo 0 1 → (q : ℝ) • x + (1-(q : ℝ)) • y ∈ S) :
    Convex ℝ (closure S) := by
  intro x hx y hy a b ha hb hab
  let f (r : ℝ) := r • x + (1-r) • y
  have hf : Continuous f := (continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)
  let T := Ioo (0 : ℝ) 1 ∩ range (Rat.cast : ℚ → ℝ)
  have ha' : a ∈ closure T := by
    have hl : Ioo (0 : ℝ) 1 ⊆ closure T := fun r hr =>
      isOpen_Ioo.inter_closure ⟨hr,Rat.denseRange_cast r⟩
    apply closure_minimal hl isClosed_closure
    rw [closure_Ioo zero_ne_one]
    exact ⟨ha,by linarith⟩
  have ht : T ⊆ f ⁻¹' closure S := by
    rintro _ ⟨hr,q,rfl⟩
    let g (v : Vec d × Vec d) := (q : ℝ) • v.1 + (1-(q : ℝ)) • v.2
    have hg : Continuous g := (continuous_fst.const_smul (q : ℝ)).add
      (continuous_snd.const_smul (1-(q : ℝ)))
    have hxy : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
    have hi : S ×ˢ S ⊆ g ⁻¹' S := fun _ hz => h _ hz.1 _ hz.2 q hr
    exact hg.closure_preimage_subset S (closure_mono hi hxy)
  rw [show b = 1-a by linarith]
  exact closure_minimal ht (isClosed_closure.preimage hf) ha'

end General

variable {p : Plant} {τ : Row} {X : Kind} {s : Protocol p} {R R' : Budget p}

theorem Meets.mono (hm : Meets s R) (h : R ≤ R') : Meets s R' :=
  ⟨hm.1.trans h,fun e => (hm.2 e).trans (h e)⟩

theorem OfKind.mono (hk : OfKind X s R) (h : R ≤ R') : OfKind X s R' := by
  cases X with
  | A => trivial
  | C | S => exact hk
  | D =>
    obtain ⟨ha,N,hN,hw⟩ := hk
    refine ⟨ha,N,hN,fun k h₁ => ⟨(hw k h₁).1,?_⟩⟩
    intro e a n hn
    exact ((hw k h₁).2 e a n hn).trans (by gcongr; exact h e)

theorem region_upper (p : Plant) (τ : Row) (X : Kind) : IsUpperSet (region p τ X) := by
  rintro _ _ h ⟨s,hs,hm,hk⟩
  exact ⟨s,hs,hm.mono h,hk.mono h⟩

theorem means_nonneg (h : R ∈ means p τ) : 0 ≤ R := by
  obtain ⟨s,_,n,hl,_,_,_,rfl⟩ := h
  exact fun e => average_nonneg (hl.cost_nonneg e) 0 n

theorem means_protocol (hp : Valid p) (h : R ∈ means p τ) (X : Kind) :
    ∃ s, Attains p τ X s R ∧ ∀ e, longRate (cost s e) = R e := by
  have h0 := means_nonneg h
  obtain ⟨s,q,n,hl,hr,hn,hs,rfl⟩ := h
  have hsafe := periodic_safe hp (zero_le_one.trans hr.one_le) hl hn hs
  have hmeet : Meets (periodicTable s n) (fun e => average (cost s e) 0 n) :=
    ⟨h0,fun e => (periodic_mean hl hn e).le⟩
  exact ⟨_,⟨⟨q,hr,hsafe⟩,hmeet,(periodic_finite hp s hn).allKinds hp hsafe.1 hmeet X⟩,
    periodic_mean hl hn⟩

theorem means_subset_region (hp : Valid p) (τ : Row) (X : Kind) :
    means p τ ⊆ region p τ X := by
  intro R h
  obtain ⟨s,hs,_⟩ := means_protocol hp h X
  exact ⟨s,hs⟩

theorem means_below (hs : Safe p τ s) (h : ∀ e, longRate (cost s e) < R e) :
    ∃ x ∈ means p τ, StrictlyBelow x R := by
  obtain ⟨q,hr,hq⟩ := hs.rational
  have hu : ∀ᶠ n : ℕ in atTop, ∀ e, ∀ a, average (cost s e) a n < R e :=
    eventually_all.mpr fun e => eventually_average_lt (hq.1.cost_nonneg e) (hq.1.cost_le e) (h e)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and hu).exists
  exact ⟨_,⟨s,q,n,hq.1,hr,hn,hq.2 n,rfl⟩,fun e => he e 0⟩

theorem common_closure : CommonClosure := by
  intro p hp τ X
  have hm : means p τ ⊆ region p τ X := means_subset_region hp τ X
  constructor
  · apply Subset.antisymm
    · refine closure_minimal ?_ isClosed_closure
      rintro R ⟨s,hs,hr,_⟩
      apply closure_from_above
      intro y hy
      obtain ⟨x,hx,he⟩ := means_below hs (R := y) fun e => (hr.2 e).trans_lt (hy e)
      exact ⟨x,subset_convexHull ℝ _ hx,fun e => (he e).le⟩
    · have hc : Convex ℝ (closure (means p τ)) :=
        closure_convex_of_rat fun _ h _ h' _ hq => means_rational_mix hp h h' hq
      refine closure_minimal ?_ isClosed_closure
      rintro y ⟨x,hx,hle⟩
      exact (region_upper p τ X).closure hle (closure_mono hm
        (convexHull_min subset_closure hc hx))
  · intro R _
    constructor
    · rintro ⟨s,⟨hs,_,_⟩,h⟩
      exact means_below hs h
    · rintro ⟨x,hx,hlt⟩
      obtain ⟨s,⟨hs,hr,hk⟩,he⟩ := means_protocol hp hx X
      have hle : x ≤ R := fun e => (hlt e).le
      exact ⟨s,⟨hs,hr.mono hle,hk.mono hle⟩,fun e => (he e).trans_lt (hlt e)⟩

end Attainable
end
