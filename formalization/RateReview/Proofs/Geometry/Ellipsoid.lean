module

public import RateReview.Proofs.Geometry.Center

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Geometry
open Design Effective QE


open Label
variable {S : Layout}
namespace Scale

variable (D : Scale S) {W : ℚ}

theorem round_test (W : ℚ) {k : ℕ} {args : Space S → List ℝ}
    (h : ∀ i, Expr k args (fun _ x => x i)) :
    Test k args (fun _ x => D.round W x) := by
  obtain ⟨A,_,he⟩ := D.rational W
  simp only [round,← he,form]
  apply Expr.le _ (Design.rational (D.threshold W))
  apply expr_total
  intro i
  apply expr_total
  intro j
  exact (((h i).sub (Design.rational _)).mul (Design.rational _)).mul
    ((h j).sub (Design.rational _))

theorem round_compact (hW : D.Big W) : IsCompact {x | D.round W x} := by
  have hh := (D.compact hW.1 (D.threshold W)).image
    (continuous_id.add (continuous_const (y := real D.center)))
  convert hh using 1
  ext x
  constructor
  · intro h
    exact ⟨_,h,sub_add_cancel _ _⟩
  · rintro ⟨y,hy,rfl⟩
    simpa [round,shift] using hy

theorem round_ellipsoid {U : Type} [Fintype U] {g : Net} {R : Plan g (Label S) U}
    {P n : ℕ} {p : Plant} (h : Compiled R P n p)
    (hW : D.Big W) (he : ∀ x, R.inside n x ↔ D.round W x) : Ellipsoid p := by
  have hq := D.rational W
  have ht : (0:ℝ) < D.threshold W := Rat.cast_pos.mpr (D.threshold_pos hW)
  have hi : (interior {x | R.inside n x}).Nonempty := by
    simp only [he,round]
    refine ⟨real D.center,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hc : Continuous (D.shift) := continuous_id.sub continuous_const
    exact (hq.continuous.comp hc).continuousAt.eventually
      (ge_mem_nhds (by simp [shift,hq.zero,ht]))
  obtain ⟨A,hA,hf⟩ := hq.scale (D.threshold W)⁻¹
  refine ⟨h.interior_nonempty hi,h.rationalState D.center,h.jointMatrix A,
    fun v i w j => hA _ _,?_,?_⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := h.state_surjective x
    have hx' : x ≠ 0 := by rintro rfl; exact hx rfl
    rw [h.form_state,hf,Rat.cast_inv]
    exact mul_pos (inv_pos.mpr ht) (D.definite hW.1 x hx')
  · ext x
    obtain ⟨x,rfl⟩ := h.state_surjective x
    have hs : h.state x - realState (h.rationalState D.center) = h.state (D.shift x) := rfl
    rw [h.state_mem,he,mem_ofPred_eq,hs,h.form_state,hf]
    simp only [round,Rat.cast_inv,inv_mul_le_iff₀ ht,mul_one]

theorem sum_bound {B : Type} [Fintype B] {f : B → ℝ} {u : ℝ}
    (h : ∀ i, |f i| ≤ u) : ∑ i, f i ^ 2 ≤ count B * u^2 := by
  simpa only [count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => show f i ^ 2 ≤ u^2 by
      rw [← sq_abs (f i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

theorem sum_lower {B : Type} [Fintype B] {f : B → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, u ≤ |f i|) : count B * u^2 ≤ ∑ i, f i ^ 2 := by
  simpa only [count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => show u^2 ≤ f i^2 by
      rw [← sq_abs (f i)]
      exact pow_le_pow_left₀ hu (h i) _

theorem all_bound {B : Type} [Fintype B] {f : B → ℝ} {u : ℝ}
    (h : ∀ i, f i ≤ u) : ∑ i, f i ≤ count B * u :=
  by simpa only [count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem all_lower {B : Type} [Fintype B] {f : B → ℝ} {u : ℝ}
    (h : ∀ i, u ≤ f i) : count B * u ≤ ∑ i, f i :=
  by simpa only [count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem round_start (hW : D.Big W) (x : Space S) (h : Start x) : D.round W x := by
  have hi : ∑ i, x (fresh i)^2 ≤ count S.F * 2^2 :=
    sum_bound fun i => (h.inputs i).trans (by norm_num)
  have hm : ∑ i, x (mem i)^2 ≤ count S.M * (S.H+2:ℝ)^2 :=
    sum_bound fun i => (h.memory i).trans (by linarith)
  have he : ∑ j, D.charge x j ≤ count S.J * ((D.b:ℝ) * 2^2 + count S.V * (S.H+2:ℝ)^2) := by
    apply all_bound
    intro j
    have hs : sumGate x j ≤ 0 := Finset.sum_nonpos fun _ _ => by rw [h.events]; simp
    have hg : ∑ v, x (gate j v)^2 ≤ count S.V * (S.H+2:ℝ)^2 :=
      sum_bound fun i => by rw [h.events]; simp
    unfold charge
    rw [h.selectors]
    linarith [D.b_pos,mul_nonpos_of_nonneg_of_nonpos D.a_pos.le hs]
  rw [round_iff]
  unfold energy mass
  simp only [h.payload,h.marker,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    Finset.sum_const_zero,mul_zero,add_zero]
  linarith [count_ge S.Y,D.z_pos,mul_le_mul_of_nonneg_left hi (zero_le_one.trans hW.1)]

theorem energy_corner (x : Space S) (hi : ∀ i, |x (fresh i)| = 2)
    (ht : ∀ j, |x (aux j)| = 2) :
    D.round W x ↔ (∑ i, x (mem i)^2) +
      (∑ j, ∑ v, x (gate j v)^2) +
      (∑ j, (D.a:ℝ) * (2 + x (aux j)) * sumGate x j) +
      (∑ i, x (store i)^2) + (D.z:ℝ) * x score ^ 2 ≤ mass S D.z := by
  have hi' (i) : x (fresh i)^2 = 2^2 := by rw [← sq_abs,hi]
  have ht' (j) : x (aux j)^2 = 2^2 := by rw [← sq_abs,ht]
  rw [round_iff]
  simp only [energy,charge,hi',ht',Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,count]
  constructor <;> intro h <;> linarith

theorem round_reject (W : ℚ) (x : Space S) (j : S.J) (h : Violation x j) :
    ¬ D.round W x := by
  have ht (k) : |x (aux k)| = 2 := by
    by_cases hk : k = j
    · subst k; rw [h.selected]; norm_num
    rw [h.others _ hk]; norm_num
  have hh : (∑ k, (D.a:ℝ)*(2+x (aux k))*sumGate x k) = D.a*(2+2)*sumGate x j := by
    rw [Finset.sum_eq_single j,h.selected]
    · intro k _ hk; simp [h.others _ hk]
    · simp
  rw [energy_corner D x h.inputs ht,hh]
  have he := mul_le_mul_of_nonneg_left h.sum D.a_pos.le
  push Not
  have hz := mul_nonneg D.z_pos.le (sq_nonneg (x score))
  linarith [D.a_pos,D.ha,show 0 ≤ ∑ i, x (mem i)^2 by positivity,
    show 0 ≤ ∑ k, ∑ v, x (gate k v)^2 by positivity,show 0 ≤ ∑ i, x (store i)^2 by positivity]

theorem round_excess (W : ℚ) (x : Space S) (h : Overflow x) : ¬ D.round W x := by
  rw [energy_corner D x h.inputs (fun j => by rw [h.selectors]; norm_num)]
  have hg : count S.J * (count S.V * (S.H+2:ℝ)^2) ≤ ∑ j, ∑ v, x (gate j v)^2 :=
    all_lower fun j => sum_lower (by positivity) (h.events j)
  have hm := sum_lower (by positivity) (f := fun i => x (mem i)) h.memory
  have hy := sum_lower (by norm_num) (f := fun i => x (store i)) h.payload
  have hz := mul_lt_mul_of_pos_left (show (64 : ℝ) < x score ^ 2 by nlinarith [h.marker]) D.z_pos
  simp only [h.selectors,add_neg_cancel,mul_zero,zero_mul,Finset.sum_const_zero,mass]
  linarith

end Scale

end Geometry

end Attainable
end
