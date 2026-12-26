module

public import RateReview.Proofs.Offer.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

def ceiling (d : ℕ) (β : ℚ) : Vec d := fun _ => β

def extend (β : ℚ) (K : Set (Vec d)) :=
  if K.Nonempty then K else Ici (ceiling d β)

structure Space (β : ℚ) (K : Set (Vec d)) : Prop where
  closed : IsClosed K
  upper : IsUpperSet K
  convex : Convex ℝ K
  contains : ceiling d β ∈ K
  room : (β:ℝ) < 1

theorem generated_top (hg : Generated β K) (hn : K.Nonempty) : ceiling d β ∈ K := by
  obtain ⟨B,_,hb,rfl⟩ := hg
  by_cases h : ∃ q, B q
  · obtain ⟨q,hq⟩ := h
    exact envelope_upper _ (show point q ≤ ceiling d β from fun i => (hb q hq i).2.le)
      (envelope_contains _ ⟨q,hq,rfl⟩)
  push Not at h
  have he : {x | ∃ q, B q ∧ x = point q} = ∅ := by simp [h]
  rw [he] at hn
  simp [envelope,upward] at hn

theorem space (hg : Generated β K) (h : β < 1) : Space β (extend β K) := by
  have hh : (β : ℝ) < 1 := by exact_mod_cast h
  unfold extend
  split
  · next hn =>
    have ht := generated_top hg hn
    obtain ⟨B,_,hb,rfl⟩ := hg
    exact ⟨isClosed_closure,envelope_upper _,envelope_convex _,ht,hh⟩
  exact ⟨isClosed_Ici,IsUpperSet.Ici _,convex_Ici _,mem_Ici.mpr le_rfl,hh⟩

theorem in_extend {x : Vec d} (hx : x ∈ K) : x ∈ extend β K :=
  by rwa [extend,ite_eq_left (show K.Nonempty from ⟨x,hx⟩)]

theorem back (ht : x i < β) (hx : x ∈ extend β K) : x ∈ K := by
  unfold extend at hx
  split at hx
  · exact hx
  exact (ht.not_ge (hx i)).elim

theorem back_open (ht : x i < β) (hx : x ∈ interior (extend β K)) : x ∈ interior K := by
  have hh := back ht (interior_subset hx)
  rwa [extend,ite_eq_left (show K.Nonempty from ⟨x,hh⟩)] at hx

theorem strict (hu : IsUpperSet K) (hx : x ∈ K) (hy : StrictlyBelow x y) : y ∈ interior K := by
  let S := ⋂ i, {z : Vec d | x i < z i}
  have ho : IsOpen S := isOpen_iInter_of_finite (fun _ =>
    isOpen_lt continuous_const (continuous_apply _))
  exact mem_interior.mpr ⟨S,fun _ h => hu (fun i => (mem_iInter.mp h i).le) hx,
    ho,mem_iInter.mpr hy⟩

theorem floor (hu : IsUpperSet K) (hc : IsClosed K)
    (hh : ∀ m, ∃ w ∈ K, ∀ i, w i ≤ x i + tolerance m * 2) : x ∈ K := by
  let y : ℕ → Vec d := fun m i => x i + tolerance m * 2
  have ht : Tendsto y atTop (nhds x) := tendsto_pi_nhds.mpr fun i => by
    simpa using (tendsto_const_nhds (x := x i)).add (tolerance_zero.mul_const 2)
  exact hc.mem_of_tendsto ht (.of_forall fun m => by
    obtain ⟨w,hw,he⟩ := hh m
    exact hu (show w ≤ y m from he) hw)

theorem tolerance_small (h : 0 < ε) : ∃ k, tolerance k * 2 < ε := by
  have ht := tolerance_zero.mul_const 2
  rw [zero_mul] at ht
  exact (ht.eventually (gt_mem_nhds h)).exists

end Ledger

end Attainable
end
