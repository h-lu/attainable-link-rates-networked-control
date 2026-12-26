module

public import RateReview.Proofs.Design.Writer

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE

namespace Compiled
variable {I U : Type} [Fintype I] [Fintype U] {g : Net} {D : Plan g I U}
  {P n : ℕ} {p : Plant} (h : Compiled D P n p)


def site := numbered p h.size

include h in
theorem net : network p = g := by
  rw [network,h.size,h.graph]

theorem dim_eq (v : Vertex p) : dim p v = arity D (h.site v) :=
  (h.local_data v).count

def coord (v : Vertex p) (j : Fin (dim p v)) : I :=
  whereAt D (h.site v) (Fin.cast (h.dim_eq v) j)

theorem home_coord (v : Vertex p) (j : Fin (dim p v)) : D.home (h.coord v j) = h.site v :=
  home_at ..

theorem coord_inj (v : Vertex p) : Function.Injective (h.coord v) :=
  (at_inj D (h.site v)).comp (Fin.cast_injective _)

theorem coord_surj (i : I) : ∃ v j, h.coord v j = i := by
  let v := h.site.symm (D.home i)
  have hi : D.home i = h.site v := (h.site.apply_symm_apply _).symm
  refine ⟨v,(number D _ i hi).cast (h.dim_eq v).symm,?_⟩
  rw [coord,Fin.cast_cast,Fin.cast_refl,id_eq,at_number]

abbrev Axis (p : Plant) := (v : Vertex p) × Fin (dim p v)

def iso : Axis p ≃ I := by
  apply Equiv.ofBijective (fun a : Axis p => h.coord a.1 a.2)
  constructor
  · rintro ⟨v,j⟩ ⟨w,k⟩ he
    change h.coord v j = h.coord w k at he
    have h' : v = w := h.site.injective (by rw [← h.home_coord v j,← h.home_coord w k,he])
    subst w
    rw [h.coord_inj v he]
  · intro i
    obtain ⟨v,j,he⟩ := h.coord_surj i
    exact ⟨⟨v,j⟩,he⟩

def state (x : I → ℝ) : State p := fun v j => x (h.coord v j)

def view (x : State p) (i : I) := x (h.iso.symm i).1 (h.iso.symm i).2

@[simp] theorem state_view (x : State p) : h.state (h.view x) = x := by
  funext v j
  change x (h.iso.symm (h.iso ⟨v,j⟩)).1 (h.iso.symm (h.iso ⟨v,j⟩)).2 = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem view_state (x : I → ℝ) : h.view (h.state x) = x := by
  funext i
  exact congrArg x (h.iso.apply_symm_apply i)

theorem state_surjective : Function.Surjective h.state := fun x => ⟨_,h.state_view x⟩
theorem state_injective : Function.Injective h.state := Function.LeftInverse.injective h.view_state

theorem state_local (x : I → ℝ) (v : Vertex p) :
    List.ofFn (h.state x v) = localArgs D (h.site v) x := by
  rw [List.ofFn_congr (h.dim_eq v),localArgs]
  congr 1

theorem state_whole (x : I → ℝ) : flatten p (h.state x) = whole D x := by
  rw [flatten,whole,List.ofFn_congr h.size]
  congr 2
  funext v
  rw [state_local]
  rfl

theorem state_mem (x : I → ℝ) : h.state x ∈ target p ↔ D.inside n x := by
  change Holds p.goal (flatten p (h.state x)) ↔ _
  rw [state_whole,h.goal_eval]

def space : (I → ℝ) ≃ₜ State p where
  toFun := h.state
  invFun := h.view
  left_inv := h.view_state
  right_inv := h.state_view
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

theorem image : target p = h.state '' {x | D.inside n x} := by
  ext y
  obtain ⟨x,rfl⟩ := h.state_surjective y
  rw [h.state_mem,h.state_injective.mem_set_image]
  rfl

end Compiled

end Design

end Attainable
end
