module

public import RateReview.Proofs.Line.Endpoints

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Line
open Effective Grid Rhythm Offer Offerings Ledger Universal

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ} {s t r : ℝ}
    {p : Plant} {τ : Attainable.Row} {X : Kind} {v : Vec 4}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R T : Menu 4} {f : Tape 4} {B : Amount}


theorem hit_iff (a z) : hit .A (split (embed a z)) ↔ V a z := by
  rw [← realizes]
  constructor
  · rintro (⟨j,hj⟩|⟨_,j,x,ha,hx⟩)
    · have he := eq_of_le hj
      unfold endPrice at he
      split at he <;> linarith [(embed_mem a z).1,(embed_mem a z).2]
    exact ⟨j,x,ha,eq_of_le hx⟩
  rintro ⟨j,x,ha,he⟩
  exact .inr ⟨rfl,j,x,ha,(congrArg split he).le⟩

theorem section_iff (a z) : split (embed a z) ∈ data.U .A ↔ V a z := by
  rw [← hit_iff]
  have hm := image_segment a z
  exact ⟨fun h' => h'.2.resolve_left (boundary hm).2,fun h' => ⟨inside hm,.inr h'⟩⟩

theorem bad_section : ¬ MeasurableSet {t ∈ segment | split t ∈ data.U .A} := by
  apply nonBorel
  exact fun a z => ⟨fun h' => (section_iff a z).mp h'.2,
    fun h' => ⟨image_segment a z,(section_iff _ _).mpr h'⟩⟩

theorem bad_boundary : ¬ MeasurableSet (frontier data.K ∩ data.U .A) := by
  intro h'
  apply bad_section
  have hh : {t ∈ segment | split t ∈ data.U .A} =
      segment ∩ split ⁻¹' (frontier data.K ∩ data.U .A) := by
    ext t
    exact ⟨fun h' => ⟨h'.1,boundary h'.1,h'.2⟩,fun h' => ⟨h'.1,h'.2.2⟩⟩
  rw [hh]
  exact measurableSet_Icc.inter (h'.preimage continuous_split.measurable)

theorem square : Bipartite squareNet := by
  refine ⟨by unfold GraphOK; decide,by decide,{0,1},?_⟩
  simp [squareNet]

variable {L : Branch.Hub squareNet} {Z : line.Solver}
  (hw : Realize.Model L rfl Z M P p)

include hw
theorem price_hit (ha : hit X v) : v ∈ pricedRegion p (firstEdges 4) τ X := by
  rcases ha with ⟨j,he⟩|⟨rfl,j,x,hx,he⟩
  · exact priced_upper _ _ _ _ he (Realize.sufficient hw (nonneg (end_mem j))
      ((end_offer M P τ X j).right _))
  exact priced_upper _ _ _ _ he (Realize.sufficient hw (nonneg (small j x))
    ((universal_offer M P τ hx).presents.left _))

theorem table (τ) : tableEnvelope p (firstEdges 4) τ β = K := by
  apply Subset.antisymm
  · apply envelope_min _ closed upper convex
    rintro x ⟨b,rfl,hb,z,hz,he⟩
    have hx : point b ∈ pricedRegion p (firstEdges 4) τ .A :=
      priced_upper _ _ _ _ (show extractRates p (firstEdges 4) z ≤ point b from
        fun i => (he i).le) (extract_region (Realize.binary hw) (means_subset_region hw.valid _ _ hz))
    obtain ⟨u,B,hu⟩ := Realize.necessary hw hx
    exact hu.toValidated.contained space rules hu.rates
  · have hh (j) : split (endPrice j) ∈ tableEnvelope p (firstEdges 4) τ β :=
      priced_subset_table (X := .A) (Realize.binary hw) (subpeak_of_box (inside (end_mem j)))
        (subset_closure (price_hit hw (.inl ⟨j,le_rfl⟩)))
    have hs : corners ⊆ tableEnvelope p (firstEdges 4) τ β := by
      rintro v (rfl|hv)
      · exact hh 0
      rw [mem_singleton_iff] at hv
      rw [hv]; exact hh 1
    rintro x ⟨z,hz,he⟩
    exact envelope_upper _ he (convexHull_min hs (envelope_convex _) hz)

theorem realizes_line (τ) : Fits h β true p (firstEdges 4) τ data := by
  refine ⟨table hw τ,fun X _ => ?_⟩
  ext v
  constructor
  · rintro ⟨hb,hv⟩
    refine ⟨hb,or_iff_not_imp_left.mpr fun ho => ?_⟩
    obtain ⟨u,B,hu⟩ := Realize.necessary hw hv
    obtain ⟨_,_,ha⟩ := witness_outcome hu rules ho (((subpeak_of_box hb) 0).2.trans space.room)
    exact hit_of ha
  rintro ⟨hb,hh⟩
  refine ⟨hb,?_⟩
  rcases hh with hh|hh
  · apply Necessity.table_interior (Realize.binary hw) τ X β
    change v ∈ interior (tableEnvelope p (firstEdges 4) τ β)
    rwa [table hw τ]
  exact price_hit hw hh

omit hw in
theorem section_of {shape : Plant → Prop} (ha : Geometry.Available shape) :
    BoundarySection shape := by
  obtain ⟨L⟩ := Branch.hub_exists square (by decide)
  obtain ⟨Z⟩ := line.plan.book.game.mission.solvable
  change line.Solver at Z
  obtain ⟨f,_,hf⟩ := Branch.compile ha (Realize.plan L rfl Z) (Scroll.Plan.law Z)
    (controller Z trivialMeter trivialMeter)
  obtain ⟨hs,hw⟩ := hf 0
  change Realize.Model L rfl Z trivialMeter trivialMeter (f 0) at hw
  exact ⟨f 0,data,⟨⟨_,L.mem,hw.net⟩,hw.valid,hw.common,hw.depth,hw.measured,hs,hw.contracts⟩,
    (Realize.binary hw).2.2,hw.forgets (Offer.forgets rfl Z trivialMeter trivialMeter),
    rfl,realizes_line hw,fun _ ht => ⟨boundary ht,fun _ hv => minimal hv⟩,
    bad_section,bad_boundary⟩

end Line

end Attainable
end
