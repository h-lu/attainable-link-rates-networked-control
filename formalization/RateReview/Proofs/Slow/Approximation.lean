module

public import RateReview.Proofs.Slow.Polygons

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


open scoped Topology

def relax {d : ℕ} (m : ℕ) (x : Vec d) : Vec d := fun i => x i + tolerance m

theorem relax_lim {d : ℕ} (x : Vec d) : Tendsto (fun m => relax m x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa [relax] using (tendsto_const_nhds (x := x i)).add tolerance_zero

theorem omitted {j m : ℕ} (hj : m < j) (s : ℕ) :
    tip ≤ relax m (offset j (stage j s)) := by
  have he := tol_down (show m+1 ≤ j+4 by omega)
  rw [tol_half m] at he
  have hf := tolerance_pos (stage j s)
  have ht := tolerance_pos (j+4)
  intro i
  simp only [tip,relax,offset,z,curve,u]
  split <;> nlinarith [sq_nonneg (tolerance (j+4))]

theorem approximate_sites (A : BoundArray) (m : ℕ) {x : Vec 2} (hx : x ∈ sites A) :
    relax m x ∈ upperPolytope (vertices A m) := by
  have ht : tip ∈ upperPolytope (vertices A m) := by
    rw [← point_tip]
    exact poly_vertex List.mem_cons_self
  rcases hx with rfl|⟨j,s,ha,rfl⟩
  · exact upward_upper _ (fun i => le_add_of_nonneg_right (tolerance_pos _).le) ht
  by_cases hj : j ≤ m
  · have hi : active A j (min s m) := fun i h => ha i ((lt_min_iff.mp h).1)
    have h := poly_vertex (vertex_mem hj (min_le_right _ _) hi)
    rw [point_shift] at h
    apply upward_upper _ _ h
    intro i
    simp only [relax,offset]
    rcases le_total s m with hl|hl
    · rw [min_eq_left hl]
      exact le_add_of_nonneg_right (tolerance_pos _).le
    · rw [min_eq_right hl]
      linarith [tol_down (show m ≤ stage j m by unfold stage; omega),tolerance_pos (stage j s)]
  · exact upward_upper _ (omitted (lt_of_not_ge hj) s) ht

theorem approximate (A : BoundArray) (m : ℕ) {x : Vec 2} (hx : x ∈ body A) :
    relax m x ∈ upperPolytope (vertices A m) := by
  refine envelope_min (U := relax m ⁻¹' upperPolytope (vertices A m))
    (fun _ => approximate_sites A m)
    ((poly_closed _).preimage (by unfold relax; fun_prop)) ?_ ?_ hx
  · exact fun _ _ h => upward_upper _ (fun i => add_le_add_left (h i) _)
  · intro y hy z hz a b ha hb hab
    change relax m (a • y + b • z) ∈ upperPolytope (vertices A m)
    have he : relax m (a • y + b • z) = a • relax m y + b • relax m z := by
      funext i
      simp only [relax,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination -tolerance m * hab
    rw [he]
    exact upward_convex (convex_convexHull ℝ _) hy hz ha hb hab

theorem description {A : BoundArray} (hA : Computable A) : ComputableDescription (body A) := by
  refine ⟨vertices A,c_vertices hA,fun m => ⟨List.cons_ne_nil _ _,?_⟩⟩
  apply Metric.hausdorffEDist_le_of_mem_edist
  · exact fun x hx => ⟨x,poly_subset _ _ hx,by simp⟩
  · intro x hx
    refine ⟨_,approximate A m hx,?_⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_pi_le_iff (tolerance_pos m).le]
    intro i
    simp [relax,abs_of_pos (tolerance_pos m)]

theorem body_iff {A : BoundArray} {x : Vec 2} :
    x ∈ body A ↔ ∀ m, relax m x ∈ upperPolytope (vertices A m) :=
  ⟨fun h _ => approximate A _ h,fun h =>
    isClosed_closure.mem_of_tendsto (relax_lim x) (Eventually.of_forall fun m =>
      poly_subset _ _ (h m))⟩

end Slow

end Attainable
end
