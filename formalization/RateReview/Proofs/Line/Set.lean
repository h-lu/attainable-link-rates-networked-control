module

public import RateReview.Proofs.Universal.Finite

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


open scoped Pointwise

def corners : Set (Vec 4) := {split (1/4), split (3/4)}
def K : Set (Vec 4) := upward (convexHull ℝ corners)
abbrev β : ℚ := 7/8
abbrev h : ℚ := 3/4

theorem room : Room 4 h β := by norm_num [Room,h,β]

theorem nonneg (ht : t ∈ segment) : 0 ≤ split t := by
  intro i
  simp only [split,symmetricPrices,Pi.zero_apply]
  split <;> linarith [ht.1,ht.2]

theorem inside (ht : t ∈ segment) : split t ∈ box 4 h := by
  intro i
  refine ⟨nonneg ht i,?_⟩
  simp only [split,symmetricPrices,h]; push_cast
  split <;> linarith [ht.1,ht.2]

theorem continuous_split : Continuous split := by
  apply continuous_pi; intro i
  unfold split symmetricPrices
  split
  · exact continuous_id
  exact continuous_const.sub continuous_id

theorem eq_of_le (he : split s ≤ split t) : s = t := by
  have h₀ : s ≤ t := he 0
  have h₁ : 1-s ≤ 1-t := he 1
  linarith

theorem mix (b : ℝ) :
    (1-b) • split (1/4) + b • split (3/4) = split (1/4+b/2) := by
  funext i
  simp only [split,symmetricPrices,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> ring

theorem segment_eq : convexHull ℝ corners = split '' segment := by
  rw [corners,convexHull_pair,segment_eq_image]
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,⟨by linarith [hu.1],by linarith [hu.2]⟩,(mix u).symm⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨2*(u-1/4),⟨by linarith [hu.1],by linarith [hu.2]⟩,
    by dsimp only; rw [mix]; congr 1; ring⟩

theorem closed : IsClosed K := by
  have he : K = convexHull ℝ corners + Ici 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact mem_add.mpr ⟨_,hy,x-y,sub_nonneg.mpr he,add_sub_cancel ..⟩
    intro h
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp h
    exact ⟨y,hy,le_add_of_nonneg_right hz⟩
  rw [he]
  exact isClosed_Ici.add_left_of_isCompact ((show corners.Finite by simp [corners]).isCompact_convexHull ℝ)

theorem convex : Convex ℝ K := upward_convex (convex_convexHull ..)
theorem upper : IsUpperSet K := by
  rintro x y h ⟨u,hu,he⟩
  exact ⟨u,hu,he.trans h⟩

theorem member (ht : t ∈ segment) : split t ∈ K :=
  ⟨split t,segment_eq.symm ▸ mem_image_of_mem _ ht,le_rfl⟩

theorem minimal (hv : v ∈ K) (hle : v ≤ split t) : v = split t := by
  obtain ⟨u,hu,h⟩ := hv
  rw [segment_eq] at hu
  obtain ⟨s,_,rfl⟩ := hu
  rw [eq_of_le (h.trans hle)] at h
  exact le_antisymm hle h

theorem boundary (ht : t ∈ segment) : split t ∈ frontier K := by
  refine ⟨subset_closure (member ht),fun ho => ?_⟩
  obtain ⟨y,hy,he⟩ := Necessity.below_interior ho
  have hh := minimal hy (fun i => (he i).le)
  exact (he 0).ne (congrFun hh 0)

theorem space : Space β K := by
  have hh : (1/4 : ℝ) ∈ segment := ⟨le_rfl,by norm_num⟩
  refine ⟨closed,upper,convex,upper ?_ (member hh),by norm_num [β]⟩
  intro i
  simp only [split,symmetricPrices,ceiling,β]
  split <;> norm_num

end Line

end Attainable
end
