module

public import RateReview.Proofs.Range.Tree

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


open scoped Topology

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

variable {D : RangeData d} {w : Bool}

theorem below_interior {S : Set (Vec d)} {x : Vec d} (hx : x ∈ interior S) :
    ∃ y ∈ S, StrictlyBelow y x := by
  let f : ℕ → Vec d := fun n i => x i - tolerance n
  have ht : Tendsto f atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i => by
    simpa using (tendsto_const_nhds (x := x i)).sub tolerance_zero
  obtain ⟨n,hn⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hx)).exists
  exact ⟨f n,hn,fun i => sub_lt_self _ (tolerance_pos n)⟩

theorem table_interior (hb : BinaryDesign p j) (τ : Row) (X : Kind) (β : ℚ) :
    interior (tableEnvelope p j τ β) ⊆ pricedRegion p j τ X := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := below_interior hx
  obtain ⟨z,hz,hzx⟩ := below_of_closure (table_subset_priced hb τ X β hy) hyx
  exact priced_upper p j τ X (show z ≤ x from fun i => (hzx i).le) hz

theorem vertical_region (p : Plant) (j : Pricing d) (X : Kind) :
    pricedRegion p j .reserve X ⊆ pricedRegion p j .base X := by
  rintro x ⟨s,⟨r,hr,hs⟩,hm,hk⟩
  exact ⟨s,⟨1,rfl,hs.mono (le_of_lt hr)⟩,hm,hk⟩

theorem vertical_table (p : Plant) (j : Pricing d) (β : ℚ) :
    tableEnvelope p j .reserve β ⊆ tableEnvelope p j .base β := by
  apply envelope_mono
  rintro x ⟨b,he,hp,a,⟨s,q,n,hl,hr,hn,hs,ha⟩,hlt⟩
  refine ⟨b,he,hp,a,⟨s,1,n,hl,?_,hn,hs.mono ?_,ha⟩,hlt⟩
  · exact Rat.cast_one
  · rw [Rat.cast_one]
    exact le_of_lt hr

theorem necessary (hb : BinaryDesign p j) (hroom : Room d h β)
    (hfit : Fits h β w p j τ D) : NecessaryData h β w τ D := by
  have he := hfit.2
  have hA := he .A (Or.inr (by simp))
  have hC := he .C (Or.inr (by simp))
  have hD := he .D (Or.inr (by simp))
  constructor
  · unfold CoreData
    rw [← hA,← hC,← hD,← hfit.1]
    refine ⟨isClosed_closure,envelope_upper _,generated hb τ β,?_,?_,?_,?_,?_,
      analytic hb τ hroom,compute_desc hb τ hroom,modulus_desc hb τ hroom⟩
    · split
      · next hw =>
        rw [← he .S (.inl hw)]
        exact ⟨inter_subset_inter_right _ (table_interior hb _ _ _),
          fun _ h => ⟨h.1,region_finite_subset hb.1 .D h.2⟩⟩
      · exact inter_subset_inter_right _ (table_interior hb _ _ _)
    · rintro x ⟨hx,s,hs,hm,ha,_⟩
      exact ⟨hx,s,hs,hm,ha⟩
    · rintro x ⟨hx,s,hs,hm,_⟩
      exact ⟨hx,s,hs,hm,trivial⟩
    · exact fun _ hx => ⟨hx.1,priced_subset_table hb (subpeak_of_box hroom hx.1)
        (subset_closure hx.2)⟩
    · exact ⟨inter_subset_left,fun _ hx _ hy hle => ⟨hy,priced_upper _ _ _ _ hle hx.2⟩⟩
  · intro hw
    have hS := he .S (.inl hw)
    cases τ with
    | base => exact nominal_list hb h hS
    | reserve => simp only [← hS]; exact reserve_list hb h

end Necessity

theorem range_necessity : RangeNecessity := by
  intro d h β hr p j hb w
  refine ⟨fun _ _ => Necessity.necessary hb hr,fun base plus hbase hplus => ?_⟩
  constructor
  · rw [← hbase.1,← hplus.1]
    exact Necessity.vertical_table p j β
  · intro X hX
    rw [← hbase.2 X hX,← hplus.2 X hX]
    exact fun _ hx => ⟨hx.1,Necessity.vertical_region p j X hx.2⟩

end Attainable
end
