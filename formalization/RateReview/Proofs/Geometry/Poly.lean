module

public import RateReview.Proofs.Geometry.Intervals

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


open Label
open scoped Topology
variable {S : Layout}

def stretch (x : Space S) : Space S
  | aux j => x (aux j) + sumGate x j
  | i => x i

def shear {R : Type} [AddCommGroup R] (x : Label S → R) : Label S → R
  | aux j => x (aux j) - ∑ v, x (gate j v)
  | i => x i

def shearMap (S : Layout) : Space S →ₗ[ℝ] Space S where
  toFun := shear
  map_add' := by
    intro x y
    funext i
    cases i <;> simp [shear,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c x
    funext i
    cases i <;> simp [shear,mul_sub,Finset.mul_sum]

def lower : Codes S
  | aux _ => -10 - Fintype.card S.V * (S.H + 4 : ℚ)
  | i => -bound i

def higher : Codes S
  | aux _ => 2
  | i => bound i

def poly (x : Space S) := stretch x ∈ Icc (real lower) (real higher)

theorem poly_hull (S : Layout) : Hull {x : Space S | poly x} := by
  have hlo (i : Label S) : lower i < 0 := by
    cases i with
    | aux j =>
      simp only [lower]
      exact sub_neg_of_lt (lt_of_lt_of_le (b := 0) (by norm_num) (by positivity))
    | _ => exact neg_lt_zero.mpr (bound_pos _)
  have hhi (i : Label S) : 0 < higher i := by
    cases i with
    | aux _ => norm_num [higher]
    | _ => exact bound_pos _
  have H := (hull_box lower higher (fun i => (hlo i).le.trans (hhi i).le)).linear
    (shearMap S) shear (by
      intro x
      funext i
      change shear (real x) i = real (shear x) i
      cases i <;> simp [shear,real])
  have he : {x : Space S | poly x} = shearMap S '' Icc (real lower) (real higher) := by
    ext x
    constructor
    · intro hx
      refine ⟨stretch x,hx,?_⟩
      change shear _ = _
      funext i
      cases i <;> simp [stretch,shear,sumGate]
    · rintro ⟨y,hy,rfl⟩
      change stretch (shear y) ∈ Icc (real lower) (real higher)
      rwa [show stretch (shear y) = y by funext i; cases i <;> simp [stretch,shear,sumGate]]
  rwa [he]

theorem poly_interior (S : Layout) : (interior {x : Space S | poly x}).Nonempty := by
  have hc (i : Label S) : Continuous (fun x => stretch x i) := by
    cases i <;> simp only [stretch,sumGate] <;> fun_prop
  have he (i : Label S) : real lower i < stretch 0 i ∧ stretch 0 i < real higher i := by
    cases i <;> norm_num [real,lower,higher,bound,stretch,sumGate] <;> try constructor
    all_goals linarith [H_ge S,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card S.V)) (show (0 : ℝ) ≤ S.H + 4 by positivity)]
  refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact Eventually.and
    (eventually_all.mpr fun i => (hc i).continuousAt.eventually (le_mem_nhds (he i).1))
    (eventually_all.mpr fun i => (hc i).continuousAt.eventually (ge_mem_nhds (he i).2))

theorem in_poly {x : Space S} (h : ∀ i, |x i| ≤ bound i)
    (hs : ∀ j, x (aux j) + sumGate x j ≤ 2) : poly x := by
  constructor
  · intro i
    cases i with
    | aux j =>
      have hh := sumGate_lower h j
      have ha := (abs_le.mp (h (aux j))).1
      norm_num [real,bound,lower,stretch] at ha ⊢
      linarith
    | _ => simpa [stretch,real,lower] using (abs_le.mp (h _)).1
  · intro i
    cases i with
    | aux j => simpa [stretch,real,higher] using hs j
    | _ => exact (abs_le.mp (h _)).2

def parallel (S : Layout) : Body S where
  ok := poly
  compact := (poly_hull S).compact
  formula := by
    intro k args h
    apply interval_test (r := stretch)
    intro i
    cases i with
    | aux j => exact (h _).add (expr_total fun _ => h _)
    | _ => exact h _
  start := by
    intro x h
    apply in_poly h.bound
    intro j
    have hg : sumGate x j ≤ 0 := Finset.sum_nonpos fun i _ => by rw [h.events]; simp
    rw [h.selectors j]
    linarith
  small := by
    intro x h i
    have h1 := h.1 (fresh i)
    have h2 := h.2 (fresh i)
    norm_num [stretch,real,lower,higher,bound] at h1 h2
    exact (abs_le.mpr ⟨h1,h2⟩).trans (radius_ge S)
  margin := 1/2
  pos := by norm_num
  le := le_rfl
  allow := by
    intro x δ s _ hs hu hd h
    apply in_poly (h.bound (by linarith) hs)
    intro j
    linarith [(abs_le.mp (h.selectors j)).2,h.disabled j]
  reject := by
    intro x j h hx
    have he := hx.2 (aux j)
    norm_num [stretch,real,higher] at he
    linarith [h.selected,h.sum]
  excess := by
    intro x h hx
    have he := hx.2 score
    norm_num [stretch,real,higher,bound] at he
    exact h.marker.not_ge he

theorem compiled_parallel {U : Type} [Fintype U] {g : Net} {D : Plan g (Label S) U}
    {P n : ℕ} {p : Plant} (h : Compiled D P n p)
    (he : ∀ x, D.inside n x ↔ parallel S x) : Polytope p := by
  apply h.polytope
  · simp only [he]; exact poly_interior S
  · simp only [he]; exact poly_hull S

end Geometry

end Attainable
end
