module

public import RateReview.Proofs.Slow.Data

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


variable {A : BoundArray}

theorem nonneg {x : Vec 2} (hx : x ∈ body A) : 0 ≤ x := by
  refine envelope_min (U := Ici 0) ?_ isClosed_Ici (IsUpperSet.Ici _) (convex_Ici _) hx
  rintro _ (rfl|⟨j,s,_,rfl⟩)
  · exact fun i => (tip_pos i).1.le
  · exact fun i => (offset_pos j s i).1.le

theorem rational_interior (A : BoundArray) :
    slowBox ∩ interior (body A) ⊆ rationalUpper (body A) := by
  rintro x ⟨hx,h⟩
  obtain ⟨y,hy,hle⟩ := below_interior h
  choose q hq hq' using fun i => fraction_between (hle i)
  exact ⟨hx,q,⟨fun i => ⟨(nonneg hy i).trans (hq i).le,(hq' i).le.trans (hx i).2⟩,
    envelope_upper _ (fun i => (hq i).le) hy⟩,fun i => (hq' i).le⟩

theorem core (hA : Computable A) (w : Bool) :
    CoreData (3/4) (7/8) w (compatibleTuple (body A)) := by
  unfold CoreData
  simp only [compatibleTuple,reduceCtorEq,ite_true,ite_false]
  have hd := d_data hA
  refine ⟨isClosed_closure,envelope_upper _,generated_body hA,?_,Subset.rfl,?_,Subset.rfl,
    ⟨inter_subset_left,fun _ h _ hy hxy => ⟨hy,envelope_upper _ hxy h.2⟩⟩,
    analytic_data hA,c_of_d hd,hd⟩
  · split
    · exact ⟨rational_interior _,Subset.rfl⟩
    exact rational_interior _
  · rintro x ⟨hx,q,hq,h⟩
    exact ⟨hx,envelope_upper _ h hq.2⟩

theorem rational_of_dyadic {d : ℕ} {x : Vec d} (h : Dyadic x) :
    ∃ q : RatVec d, point q = x := by
  choose m k he using h
  refine ⟨fun i => mulF (m i,0) (epsF (k i)),?_⟩
  funext i
  simp only [point,rat_mulF,Rat.cast_mul,epsF_val,he]
  simp [rat]

theorem excludes (h : ContainsPR A) (p : Plant) (g : Pricing 2)
    (hr : RealizesClosure (body A) p g .base) : ¬ AllRationals (body A) p g .base .S := by
  intro wall
  obtain ⟨x,hx,hd,_,he⟩ := obstruction A p g .base hr
  obtain ⟨q,rfl⟩ := rational_of_dyadic hd
  obtain ⟨s,hs,hm,hk⟩ := wall q hx
  obtain ⟨B,_,hb⟩ := FiniteState.excess hk hs.legal hm
  obtain ⟨m,hB⟩ := exists_nat_gt B
  have hn := hb.bound (Nat.succ_pos m) (hB.le.trans (by simp))
  obtain ⟨i,hi⟩ := h (fun k => (m+1)*2^k) (by fun_prop) (fun k => by positivity)
  obtain ⟨k,hk'⟩ := he s ⟨hs,hm,trivial⟩ _ hn i
  exact (hk' k le_rfl).ne (hi k)

theorem necessary (hA : Computable A) :
    NecessaryData (3/4) (7/8) true .base (compatibleTuple (body A)) :=
  ⟨core hA _,fun _ => nominal_data hA⟩

theorem room : Room 2 (3/4) (7/8) := by norm_num [Room]

variable {shape : Plant → Prop}

theorem from_fits {p : Plant} {g : Pricing 2} {τ : Row} (hb : BinaryDesign p g)
    (h : Fits (3/4) (7/8) false p g τ (compatibleTuple (body A))) :
    RealizesClosure (body A) p g τ ∧ AllRationals (body A) p g τ .D := by
  have he : tableEnvelope p g τ (7/8) = body A := h.1
  constructor
  · refine ⟨hb,?_⟩
    rw [← he]
    exact Subset.antisymm
      (fun _ hx => ⟨hx.1,priced_subset_table hb (subpeak_of_box room hx.1) hx.2⟩)
      (inter_subset_inter_right _ (table_subset_priced hb _ _ _))
  · intro q hq
    have hm : point q ∈ slowBox ∩ pricedRegion p g τ .D := by
      rw [slowBox,h.2 .D (Or.inr (by simp))]
      simp only [compatibleTuple,reduceCtorEq,ite_false]
      exact ⟨hq.1,q,hq,le_rfl⟩
    exact hm.2

theorem realize (h : RangeRealization shape) (hA : Computable A) :
    ∃ p j, shape p ∧ Forgets p ∧ ∀ τ,
      RealizesClosure (body A) p j τ ∧ AllRationals (body A) p j τ .D := by
  let g : Net := ⟨3,[(0,1),(0,2)]⟩
  have hg : Bipartite g := by
    refine ⟨?_,by decide,⟨{0},?_⟩⟩ <;> simp [GraphOK,g]
  let D := compatibleTuple (body A)
  have ha : Admissible (3/4) (7/8) false (.reserveOnly D) :=
    ⟨core hA _,fun he => Bool.false_ne_true he |>.elim⟩
  obtain ⟨p,⟨_,hp,hc,_,_,hs,_⟩,hj,hr,hf⟩ := h _ _ _ room _ _ ha _ hg rfl
  exact ⟨p,_,hs,hf D rfl,fun τ => from_fits ⟨hp,hc,hj⟩ (by cases τ; exact hr.2; exact hr.1)⟩

theorem conclusion (h : RangeRealization shape) : SlowRegion shape := by
  intro A hA _
  exact ⟨body A,⟨tip,envelope_contains _ (Or.inl rfl)⟩,isClosed_closure,envelope_upper _,
    generated_body hA,description hA,obstruction A,realize h hA,
    fun hp => ⟨excludes hp,necessary hA⟩⟩

end Slow

end Attainable
end
