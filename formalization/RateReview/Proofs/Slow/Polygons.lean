module

public import RateReview.Proofs.Slow.Exposure

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


open scoped Topology

variable {A : BoundArray}

def vertex (A : BoundArray) (j s : ℕ) := if active A j s then shift j (stage j s) else tipCode

def vertices (A : BoundArray) (m : ℕ) :=
  tipCode :: (initial (fun j => initial (vertex A j) (m+1)) (m+1)).flatten

theorem c_vertices (hA : Computable A) : Computable (vertices A) := by
  have hv : Computable (fun t : ℕ × ℕ => vertex A t.1 t.2) :=
    c_ite (c_active hA) (Primrec.to_comp (by fun_prop)) (.const _)
  have hi : Computable (fun m => initial (fun j => initial (vertex A j) (m+1)) (m+1)) := by
    apply c_initial (f := fun m j => initial (vertex A j) (m+1)) (Primrec.to_comp (by fun_prop))
    apply c_initial (n := fun t : ℕ × ℕ => t.1 + 1) (f := fun t => vertex A t.2)
      (Primrec.to_comp (by fun_prop))
    exact hv.comp (g := fun t : (ℕ × ℕ) × ℕ => (t.1.2,t.2)) (.pair (.comp .snd .fst) .snd)
  exact PR.cons.to_comp.comp ((Computable.const _).pair (Primrec.list_flatten.to_comp.comp hi))

theorem vertex_mem {m j s : ℕ} (hj : j ≤ m) (hs : s ≤ m) (ha : active A j s) :
    shift j (stage j s) ∈ vertices A m := by
  have he : shift j (stage j s) = vertex A j s := by simp [vertex,ha]
  rw [he]
  exact List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_,
    List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩,
    List.mem_map.mpr ⟨s,List.mem_range.mpr (Nat.lt_succ_of_le hs),rfl⟩⟩)

theorem in_sites {q : RatVec 2} {m} (h : q ∈ vertices A m) : point q ∈ sites A := by
  rcases List.mem_cons.mp h with rfl|h
  · exact Or.inl point_tip
  obtain ⟨l,hl,hq⟩ := List.mem_flatten.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  by_cases ha : active A j s
  · exact .inr ⟨j,s,ha,by simp [vertex,ha]⟩
  · exact .inl (by simp [vertex,ha])

theorem generated_body (hA : Computable A) : Generated (7/8) (body A) := by
  let B := fun q => ∃ m, q ∈ vertices A m
  have hb : REPred B := by
    have hm : PrimrecPred (fun t : RatVec 2 × List (RatVec 2) => t.1 ∈ t.2) := by
      have he : PrimrecPred (fun t : RatVec 2 × List (RatVec 2) =>
          ∃ q ∈ t.2, t.1 = q) := by fun_prop
      exact he.of_eq fun _ => by simp
    apply re_exists (P := fun t : RatVec 2 × ℕ => t.1 ∈ vertices A t.2)
    exact Effective.preimage (f := fun t : RatVec 2 × ℕ => (t.1,vertices A t.2))
      hm.computablePred (.pair .fst ((c_vertices hA).comp .snd))
  refine ⟨B,hb,?_,?_⟩
  · rintro q ⟨m,hq⟩
    rcases in_sites hq with he|⟨j,s,_,he⟩
    · rw [he]; exact tip_pos
    · rw [he]; exact offset_pos j s
  · unfold body
    congr 1
    ext x
    constructor
    · rintro (rfl|⟨j,s,ha,rfl⟩)
      · exact ⟨tipCode,⟨0,List.mem_cons_self⟩,point_tip.symm⟩
      · exact ⟨_,⟨max j s,vertex_mem (le_max_left _ _) (le_max_right _ _) ha⟩,
          (point_shift _ _).symm⟩
    · rintro ⟨q,⟨m,hq⟩,rfl⟩
      exact in_sites hq

theorem upward_closed {d : ℕ} {S : Set (Vec d)} (h : IsCompact S) : IsClosed (upward S) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose g hg hle using (show ∀ n, ∃ y ∈ S, y ≤ f n from hf)
  obtain ⟨y,hy,φ,hφ,hg'⟩ := h.tendsto_subseq hg
  exact ⟨y,hy,le_of_tendsto_of_tendsto' hg' (ht.comp hφ.tendsto_atTop) fun i => hle _⟩

theorem poly_closed (v : List (RatVec 2)) : IsClosed (upperPolytope v) :=
  upward_closed (((List.finite_toSet v).image point).isCompact_convexHull ℝ)

theorem poly_subset (A : BoundArray) (m : ℕ) : upperPolytope (vertices A m) ⊆ body A := by
  apply Subset.trans _ subset_closure
  rintro x ⟨y,hy,hle⟩
  refine ⟨y,convexHull_mono ?_ hy,hle⟩
  rintro _ ⟨q,hq,rfl⟩
  exact in_sites hq

theorem poly_vertex {v : List (RatVec 2)} {q : RatVec 2} (h : q ∈ v) :
    point q ∈ upperPolytope v :=
  ⟨point q,subset_convexHull ℝ _ ⟨q,h,rfl⟩,le_rfl⟩

end Slow

end Attainable
end
