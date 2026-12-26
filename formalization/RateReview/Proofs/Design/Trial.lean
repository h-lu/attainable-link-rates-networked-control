module

public import RateReview.Proofs.Design.Realization

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective QE


variable {I U : Type} {g : Net} {D : Plan g I U}
  {P n : ℕ} {p : Plant}

def Cube (r : ℝ) (x y : I → ℝ) := ∀ i, |y i - x i| ≤ r

def Deep (D : Plan g I U) (n : ℕ) (x : I → ℝ) := ∀ y, Cube 1 x y → D.inside n y

variable {x y z : I → ℝ} {r R : ℝ}

theorem Cube.add (h : Cube r x y) (h' : Cube R y z) : Cube (r+R) x z :=
  fun i => (abs_sub_le _ (y i) _).trans ((add_le_add (h' i) (h i)).trans_eq (add_comm _ _))

theorem Cube.mono (h : Cube r x y) (hr : r ≤ R) : Cube R x y := fun i => (h i).trans hr

theorem Deep.inside (hy : Deep D n y) : D.inside n y := hy y (fun i => by simp)

namespace Compiled

variable [Fintype I] [Fintype U] (h : Compiled D P n p)

theorem cube (x y : I → ℝ) : InCube p r (h.state x) (h.state y) ↔ Cube r x y := by
  refine ⟨fun hx i => ?_,fun hx v j => hx (h.coord v j)⟩
  obtain ⟨v,j,rfl⟩ := h.coord_surj i
  exact hx v j

theorem deep (x : I → ℝ) : AtDepth p (h.state x) ↔ Deep D n x := by
  constructor
  · intro ha y hy
    apply (h.state_mem y).mp
    apply ha
    rwa [h.depth_eq,h.cube]
  · intro ha z hz
    obtain ⟨y,rfl⟩ := h.state_surjective z
    rw [h.depth_eq,h.cube] at hz
    exact (h.state_mem y).mpr (ha _ hz)

variable [Nonempty U]

def drive (s : Protocol p) (y : ℕ → Vertex p → ℕ) (t : ℕ) : Site g → U :=
  h.label (commands p s y t)

def Step (s : Protocol p) (r : ℝ) (x : ℕ → I → ℝ) (y : ℕ → Vertex p → ℕ) (t : ℕ) :=
  (∀ v, y t v < D.K ∧ D.sense (h.site v) (y t v) n (x t)) ∧
  Cube r (transition D n (x t) (h.drive s y t)) (x (t+1))

def Trial (s : Protocol p) (r : ℝ) (x : ℕ → I → ℝ) (y : ℕ → Vertex p → ℕ) (t : ℕ) :=
  D.inside n (x 0) ∧ ∀ i < t, h.Step s r x y i

variable {s : Protocol p}

omit [Fintype I] [Fintype U] [Nonempty U] in
theorem control_ok (hs : Legal p s) (y : ℕ → Vertex p → ℕ) (t : ℕ) :
    ActionOK p (commands p s y t) := fun v => hs.2.2 v _ (by simp [← List.length_pos_iff])

theorem safe_iff (hs : Legal p s) :
    SafeAt p s r ↔ ∀ t x y, h.Trial s r x y (t+1) → Deep D n (x (t+1)) := by
  constructor
  · intro ha t x y hxy
    apply (h.deep _).mp
    apply ha.2 (t+1) (fun i => h.state (x i)) y ((h.state_mem _).mpr hxy.1) _ t (by omega)
    intro i hi
    obtain ⟨hr,hc⟩ := hxy.2 _ hi
    refine ⟨fun v => (h.reading ..).mpr (hr v),?_⟩
    rw [h.update_label (control_ok hs y i),h.cube]
    exact hc
  · intro ha
    refine ⟨hs,fun m x y hx hxy t ht => ?_⟩
    let z i := h.view (x i)
    have he (i) : h.state (z i) = x i := h.state_view _
    rw [← he,h.deep]
    apply ha t z y
    refine ⟨(h.state_mem _).mp (by rwa [he]),?_⟩
    intro i hi
    obtain ⟨hr,hc⟩ := hxy i (hi.trans_le ht)
    rw [← he i] at hr hc
    rw [← he (i+1),h.update_label (control_ok hs y i),h.cube] at hc
    exact ⟨fun v => (h.reading ..).mp (hr v),hc⟩

end Compiled

end Design

end Attainable
end
