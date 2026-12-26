module

public import RateReview.Proofs.Geometry.Poly

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


open Label
variable {S : Layout}

def count (A : Type) [Fintype A] : ℝ := Fintype.card A
theorem count_ge (A : Type) [Fintype A] : 0 ≤ count A := by unfold count; positivity

def mass (S : Layout) (z : ℝ) : ℝ :=
  (count S.M + count S.J * count S.V) * (S.H + 2 : ℝ)^2 + 9*count S.Y + 64*z

/-- First give the last coordinate enough weight for the storage test,
then give a selected violation enough weight to dominate all records. -/
structure Scale (S : Layout) where
  z : ℚ
  a : ℚ
  hz : 10 * (count S.Y + 1) ≤ (z:ℝ)
  ha : mass S z + 1 ≤ a

theorem mass_nonneg (S : Layout) {z : ℝ} (h : 0 ≤ z) : 0 ≤ mass S z := by
  unfold mass count
  positivity

theorem scale_exists (S : Layout) : Nonempty (Scale S) := by
  obtain ⟨z,hz⟩ := exists_nat_gt (10 * (count S.Y + 1))
  obtain ⟨a,ha⟩ := exists_nat_gt (mass S z + 1)
  exact ⟨⟨z,a,by push_cast; exact hz.le,by push_cast; exact ha.le⟩⟩

namespace Scale

variable (D : Scale S)

def b := (Fintype.card S.V + 1 : ℚ) * D.a ^ 2
theorem b_eq : (D.b : ℝ) = (count S.V + 1) * (D.a : ℝ)^2 := by simp [b,count]

theorem z_ge : 1 ≤ (D.z : ℝ) := by linarith [D.hz,count_ge S.Y]
theorem z_pos : 0 < (D.z : ℝ) := lt_of_lt_of_le one_pos D.z_ge
theorem a_ge : 1 ≤ (D.a : ℝ) := by linarith [D.ha,mass_nonneg S D.z_pos.le]
theorem a_pos : 0 < (D.a : ℝ) := lt_of_lt_of_le one_pos D.a_ge
theorem b_pos : 0 < (D.b : ℝ) := by
  rw [b_eq]
  exact mul_pos (by linarith [count_ge S.V]) (pow_pos D.a_pos _)

def quadTerm (x : Space S) (j : S.J) :=
  ↑D.b * x (aux j)^2 + ∑ v, (x (gate j v)^2 + (D.a : ℝ)*x (aux j)*x (gate j v))

def fixed (x : Space S) :=
  (∑ i, x (mem i)^2) + (∑ j, D.quadTerm x j) +
    (∑ i, x (store i)^2) + (D.z:ℝ) * x score ^ 2

def quad (W : ℚ) (x : Space S) :=
  (W:ℝ) * (∑ i, x (fresh i)^2) + D.fixed x

theorem product (i j : Label S) : RationalQuad fun x => x i * x j := by
  have h := (((quad_coord i).add (quad_coord j)).add ((quad_diff i j).scale (-1))).scale (1/2)
  exact h.of_eq fun x => by norm_num; ring

theorem rat_term (j : S.J) : RationalQuad (fun x => D.quadTerm x j) := by
  apply RationalQuad.add ((quad_coord _).scale D.b)
  apply quad_sum
  intro v
  exact ((quad_coord (gate j v)).add ((product (aux j) (gate j v)).scale D.a)).of_eq fun x => by ring

theorem rational (W : ℚ) : RationalQuad (D.quad W) := by
  unfold quad fixed
  apply RationalQuad.add
  · apply RationalQuad.scale
    apply quad_sum
    exact fun i => quad_coord _
  · apply RationalQuad.add _ ((quad_coord _).scale D.z)
    apply RationalQuad.add
    · apply RationalQuad.add
      · apply quad_sum
        exact fun i => quad_coord _
      · apply quad_sum
        exact fun j => rat_term D j
    · apply quad_sum
      exact fun i => quad_coord _

theorem term_lower (x : Space S) (j : S.J) :
    x (aux j)^2 + (∑ v, x (gate j v)^2) / 2 ≤ D.quadTerm x j := by
  let u := x (aux j)
  have h (v : S.V) : x (gate j v)^2 / 2 ≤
      ((D.a:ℝ)^2*u^2 + (x (gate j v)^2 + (D.a:ℝ)*u*x (gate j v))) := by
    nlinarith [sq_nonneg (x (gate j v) + D.a*u),sq_nonneg ((D.a:ℝ)*u)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => h v
  simp only [div_eq_mul_inv] at hs
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have ht : u^2 ≤ (D.a : ℝ)^2 * u^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ D.a_ge)
  unfold quadTerm
  rw [b_eq]
  unfold count
  dsimp [u] at hs ht
  linarith

theorem term_nonneg (x : Space S) (j : S.J) : 0 ≤ D.quadTerm x j :=
  le_trans (by positivity) (D.term_lower x j)

theorem fixed_nonneg (x : Space S) : 0 ≤ D.fixed x :=
  add_nonneg (add_nonneg (add_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => D.term_nonneg x j)) (by positivity))
    (mul_nonneg D.z_pos.le (sq_nonneg _))

theorem nonneg {W : ℚ} (hW : 1 ≤ (W:ℝ)) (x : Space S) : 0 ≤ D.quad W x :=
  add_nonneg (mul_nonneg (by linarith) (by positivity)) (D.fixed_nonneg _)

theorem bound_one {A : Type} [Fintype A] (f : A → ℝ) (i : A) :
    f i ^ 2 ≤ ∑ i, f i ^ 2 :=
  Finset.single_le_sum (f := fun i => f i^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem weighted_input {W : ℚ} (hW : 1 ≤ (W:ℝ)) (x : Space S) (i : S.F) :
    W * x (fresh i)^2 ≤ D.quad W x :=
  le_trans (mul_le_mul_of_nonneg_left (bound_one (fun i => x (fresh i)) i) (by linarith))
    (le_add_of_nonneg_right (D.fixed_nonneg _))

theorem bound_two {W : ℚ} (hW : 1 ≤ (W:ℝ)) (x : Space S) (i : Label S) :
    x i ^ 2 ≤ 2 * D.quad W x := by
  have hn := D.nonneg hW x
  have hm : (∑ i, x (mem i)^2) + (∑ j, D.quadTerm x j) + (∑ i, x (store i)^2)
      + x score ^ 2 ≤ D.quad W x := by
    exact le_trans (add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) D.z_ge) _)
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (by positivity)))
  have h1 : 0 ≤ ∑ i, x (mem i)^2 := by positivity
  have h2 : 0 ≤ ∑ j, D.quadTerm x j := Finset.sum_nonneg fun j _ => D.term_nonneg _ _
  have h3 : 0 ≤ ∑ i, x (store i)^2 := by positivity
  have h4 := sq_nonneg (x score)
  have h5 (j) : x (aux j)^2 + (∑ v, x (gate j v)^2) / 2 ≤ ∑ k, D.quadTerm x k :=
    (D.term_lower x j).trans (Finset.single_le_sum (f := D.quadTerm x)
      (fun k _ => D.term_nonneg x k) (Finset.mem_univ j))
  cases i with
  | fresh i =>
    exact le_trans ((le_mul_of_one_le_left (sq_nonneg _) hW).trans (D.weighted_input hW x i))
      (by linarith)
  | mem i => linarith [bound_one (fun i => x (mem i)) i]
  | gate j v => linarith [h5 j,sq_nonneg (x (aux j)),bound_one (fun v => x (gate j v)) v]
  | aux j => linarith [h5 j,show 0 ≤ ∑ v, x (gate j v)^2 by positivity]
  | store i => linarith [bound_one (fun i => x (store i)) i]
  | score => linarith

theorem definite {W : ℚ} (hW : 1 ≤ (W:ℝ)) : ∀ x ≠ 0, 0 < D.quad W x := by
  intro x hx
  by_contra! h
  apply hx
  funext i
  change x i = 0
  nlinarith [D.bound_two hW x i]

theorem compact {W : ℚ} (hW : 1 ≤ (W:ℝ)) (t : ℝ) :
    IsCompact {x | D.quad W x ≤ t} := by
  apply compact_cube (K := 2*t+1) (isClosed_le (D.rational W).continuous continuous_const)
  intro x h i
  change D.quad W x ≤ t at h
  rw [abs_le]
  constructor <;> nlinarith [D.bound_two hW x i]

end Scale

end Geometry

end Attainable
end
