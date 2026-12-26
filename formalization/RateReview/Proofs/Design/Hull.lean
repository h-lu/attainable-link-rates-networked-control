module

public import RateReview.Proofs.Design.Quadratic
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


variable {I : Type}

def real (x : I → ℚ) (i : I) := (x i : ℝ)
def Hull (S : Set (I → ℝ)) :=
  ∃ s : Set (I → ℚ), s.Finite ∧ S = convexHull ℝ (real '' s)

theorem hull_box [Finite I] (l u : I → ℚ) (h : l ≤ u) : Hull (Icc (real l) (real u)) := by
  let s := (univ : Set I).pi fun i => ({l i,u i} : Set ℚ)
  have hs : s.Finite := Set.Finite.pi fun i => by simp
  have he : real '' s = (univ : Set I).pi fun i => ({real l i,real u i} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨x,hx,rfl⟩ i hi
      rcases hx i hi with hh|hh
      · exact .inl (congrArg Rat.cast hh)
      · exact .inr (congrArg Rat.cast hh)
    · intro hx
      have hw (i : I) : ∃ y ∈ ({l i,u i} : Set ℚ), (y:ℝ) = x i := by
        rcases hx i (mem_univ _) with hh|hh
        · exact ⟨_,Or.inl rfl,hh.symm⟩
        · exact ⟨_,Or.inr rfl,hh.symm⟩
      choose w hw h' using hw
      exact ⟨w,fun i _ => hw i,funext h'⟩
  refine ⟨s,hs,?_⟩
  rw [he,convexHull_pi]
  have hh (i) : _root_.segment ℝ (real l i) (real u i) = Icc (real l i) (real u i) :=
    segment_eq_Icc (Rat.cast_le.mpr (h i))
  simp only [convexHull_pair,hh]
  ext x
  simp [Pi.le_def]

theorem Hull.linear {S : Set (I → ℝ)} (h : Hull S)
    (L : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (M : (I → ℚ) → (I → ℚ))
    (he : ∀ x, L (real x) = real (M x)) : Hull (L '' S) := by
  obtain ⟨s,hs,rfl⟩ := h
  refine ⟨M '' s,hs.image M,?_⟩
  rw [LinearMap.image_convexHull,image_image,image_image]
  congr 2
  exact funext he

theorem Hull.compact {S : Set (I → ℝ)} (h : Hull S) : IsCompact S := by
  obtain ⟨s,hs,rfl⟩ := h
  exact (hs.image _).isCompact_convexHull ℝ

namespace Compiled

variable [Fintype I] {U : Type} [Fintype U] {g : Net} {D : Plan g I U}
  {P n : ℕ} {p : Plant} (h : Compiled D P n p)
include h

def linear : (I → ℝ) →ₗ[ℝ] State p where
  toFun := h.state
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rationalState (x : I → ℚ) : RationalState p := fun v i => x (h.coord v i)

theorem polytope (hi : (interior {x | D.inside n x}).Nonempty)
    (hh : Hull {x | D.inside n x}) : Polytope p := by
  obtain ⟨s,hs,he⟩ := hh
  let L := hs.toFinset.toList.map h.rationalState
  refine ⟨by rw [h.image]; exact (h.ready.compact n).image h.space.continuous,
    h.interior_nonempty hi,L,?_⟩
  have hm : {x | ∃ q ∈ L, x = realState q} = h.linear '' (real '' s) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      exact ⟨_,⟨v,by simpa using hv,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨v,by simpa using hv,rfl⟩,rfl⟩
  rw [h.image,he,hm,← LinearMap.image_convexHull]
  rfl

end Compiled

end Design

end Attainable
end
