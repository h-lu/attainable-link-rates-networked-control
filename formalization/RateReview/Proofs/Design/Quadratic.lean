module

public import RateReview.Proofs.Design.Trial

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


variable {I J : Type} [Fintype I]

def form (A : I → I → ℚ) (x : I → ℝ) :=
  ∑ i, ∑ j, x i * (A i j : ℝ) * x j

def RationalQuad (f : (I → ℝ) → ℝ) :=
  ∃ A : I → I → ℚ, (∀ i j, A i j = A j i) ∧ ∀ x, form A x = f x

variable {f g : (I → ℝ) → ℝ}

theorem RationalQuad.of_eq (h : RationalQuad f) (he : ∀ x, f x = g x) :
    RationalQuad g := (funext he : f = g) ▸ h

theorem RationalQuad.add (h : RationalQuad f) (h' : RationalQuad g) :
    RationalQuad (fun x => f x + g x) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  refine ⟨fun i j => A i j + B i j,fun i j => by dsimp only; rw [hA,hB],fun x => ?_⟩
  simp only [← hf,← hg,form,Rat.cast_add,mul_add,add_mul,Finset.sum_add_distrib]

theorem RationalQuad.scale (h : RationalQuad f) (c : ℚ) :
    RationalQuad (fun x => (c:ℝ) * f x) := by
  obtain ⟨A,hA,hf⟩ := h
  refine ⟨fun i j => c * A i j,fun i j => by dsimp only; rw [hA],fun x => ?_⟩
  simp only [← hf,form,Rat.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_square (w : I → ℚ) : RationalQuad (fun x => (∑ i, (w i : ℝ) * x i)^2) := by
  refine ⟨fun i j => w i * w j,fun _ _ => mul_comm ..,fun x => ?_⟩
  dsimp only [form]
  rw [pow_two,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem quad_coord (i : I) : RationalQuad (fun x => x i ^ 2) :=
  (quad_square (fun j => if j = i then 1 else 0)).of_eq fun x => by simp [apply_ite Rat.cast,ite_mul]

theorem quad_diff (i j : I) : RationalQuad (fun x => (x i - x j)^2) :=
  (quad_square (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0))).of_eq
    fun x => by simp [apply_ite Rat.cast,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem quad_sum [Fintype J] (F : J → (I → ℝ) → ℝ) (h : ∀ j, RationalQuad (F j)) :
    RationalQuad (fun x => ∑ j, F j x) := by
  unfold RationalQuad at h
  choose A hA he using h
  refine ⟨fun i k => ∑ j, A j i k,fun i k => Finset.sum_congr rfl fun j _ => hA j i k,fun x => ?_⟩
  simp only [← he,form,Rat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => ∑ k, x i * (A j i k : ℝ) * x k)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem RationalQuad.test (h : RationalQuad f) {k : ℕ} {args : (I → ℝ) → List ℝ}
    (hx : ∀ i, Expr k args (fun _ x => x i)) :
    Expr k args (fun _ x => f x) := by
  obtain ⟨A,_,he⟩ := h
  simp only [← he,form]
  apply expr_total
  intro i
  apply expr_total
  intro j
  exact ((hx i).mul (rational _)).mul (hx j)

theorem RationalQuad.continuous (h : RationalQuad f) : Continuous f := by
  obtain ⟨A,_,he⟩ := h
  rw [← funext he]
  unfold form
  fun_prop

theorem RationalQuad.zero (h : RationalQuad f) : f 0 = 0 := by
  obtain ⟨A,_,he⟩ := h
  simp [← he,form]

theorem RationalQuad.interior (h : RationalQuad f) {a : ℝ} (ha : 0 < a) :
    (interior {x | f x ≤ a}).Nonempty := by
  refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact h.continuous.continuousAt.eventually (ge_mem_nhds (h.zero.trans_lt ha))

omit [Fintype I] in
theorem compact_cube {S : Set (I → ℝ)} (hc : IsClosed S)
    {K : ℝ} (hb : ∀ x ∈ S, ∀ i, |x i| ≤ K) : IsCompact S :=
  (isCompact_Icc (a := fun _ : I => -K) (b := fun _ => K)).of_isClosed_subset hc
    fun x hx => ⟨fun i => (abs_le.mp (hb x hx i)).1,fun i => (abs_le.mp (hb x hx i)).2⟩

namespace Compiled

variable {U : Type} [Fintype U] {g : Net} {D : Plan g I U}
  {P n : ℕ} {p : Plant} (h : Compiled D P n p)
include h

theorem interior_nonempty (hi : (interior {x | D.inside n x}).Nonempty) :
    (interior (target p)).Nonempty := by
  rw [h.image]
  change (interior (h.space '' {x | D.inside n x})).Nonempty
  rw [← Homeomorph.image_interior]
  exact hi.image _

def jointMatrix (A : I → I → ℚ) : JointMatrix p :=
  fun v i w j => A (h.coord v i) (h.coord w j)

theorem sum_state (u : I → ℝ) : ∑ v, ∑ j, u (h.coord v j) = ∑ i, u i := by
  rw [← Equiv.sum_comp h.iso u,Fintype.sum_sigma]
  rfl

theorem form_state (A : I → I → ℚ) (x : I → ℝ) :
    quadratic p (h.jointMatrix A) (h.state x) = form A x := by
  unfold quadratic jointMatrix state form
  refine Eq.trans ?_ (h.sum_state (fun i => ∑ j, x i * (A i j : ℝ) * x j))
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ =>
    h.sum_state (fun j => x (h.coord v i) * (A (h.coord v i) j : ℝ) * x j)

theorem ellipsoid (hf : RationalQuad f) (hp : ∀ x ≠ 0, 0 < f x) {c : ℚ} (hc : 0 < c)
    (he : ∀ x, D.inside n x ↔ f x ≤ c) : Ellipsoid p := by
  have hc' : (0 : ℝ) < c := Rat.cast_pos.mpr hc
  have hi : (interior {x | D.inside n x}).Nonempty := by
    simp only [he]
    exact hf.interior hc'
  obtain ⟨A,hA,hf⟩ := hf.scale c⁻¹
  refine ⟨h.interior_nonempty hi,0,h.jointMatrix A,fun v i w j => hA _ _,?_,?_⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := h.state_surjective x
    have hx' : x ≠ 0 := by rintro rfl; exact hx rfl
    rw [h.form_state,hf,Rat.cast_inv]
    exact mul_pos (inv_pos.mpr hc') (hp x hx')
  · ext x
    obtain ⟨x,rfl⟩ := h.state_surjective x
    have hz : realState (0 : RationalState p) = 0 := by funext v j; simp [realState]
    rw [h.state_mem,he,mem_ofPred_eq,hz,sub_zero,h.form_state,hf]
    simp only [Rat.cast_inv,inv_mul_le_iff₀ hc',mul_one]

end Compiled

end Design

end Attainable
end
