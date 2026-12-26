module

public import RateReview.Proofs.Slow.Approximation
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


open scoped Topology

abbrev Price := Fraction × Fraction

def pay (a : Price) (x : Vec 2) : ℝ := ↑(rat a.1) * x 0 + ↑(rat a.2) * x 1

theorem pos_dual {v : List (RatVec 2)} (hv : v ≠ []) {f : StrongDual ℝ (Vec 2)}
    {u : ℝ} (hf : ∀ x ∈ upperPolytope v, u < f x) {y : Vec 2} (hy : 0 ≤ y) :
    0 ≤ f y := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil v hv
  by_contra! h
  have hh := hf _ (poly_vertex hb)
  let t := (f (point b) - u) / (- f y)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hh.le) (neg_nonneg.mpr h.le)
  have he := hf _ (upward_upper _ (le_add_of_nonneg_right (smul_nonneg ht hy)) (poly_vertex hb))
  rw [map_add,map_smul,smul_eq_mul] at he
  have he' : t * (- f y) = f (point b) - u := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
  linarith

theorem rational_prices {v : List (RatVec 2)} (hv : v ≠ []) {x : Vec 2} :
    x ∈ upperPolytope v ↔ ∀ a : Price, 0 ≤ (rat a.1 : ℝ) → 0 ≤ (rat a.2 : ℝ) →
      ∃ b ∈ v, pay a (point b) ≤ pay a x := by
  constructor
  · rintro ⟨y,hy,hle⟩ a ha hb
    by_contra! h
    have hlin : IsLinearMap ℝ (pay a) := by
      constructor <;> intros <;> simp [pay] <;> ring
    have hsub : {x | ∃ q ∈ v, point q = x} ⊆ {t | pay a x < pay a t} := by
      rintro _ ⟨q,hq,rfl⟩
      exact h q hq
    have hlt : pay a x < pay a y := convexHull_min hsub (convex_halfSpace_gt hlin _) hy
    exact hlt.not_ge (add_le_add (mul_le_mul_of_nonneg_left (hle 0) ha)
      (mul_le_mul_of_nonneg_left (hle 1) hb))
  intro h
  by_contra hn
  obtain ⟨f,u,hx,hf⟩ := geometric_hahn_banach_point_closed
    (upward_convex (convex_convexHull ℝ _)) (poly_closed _) hn
  let e (i : Fin 2) : Vec 2 := Pi.single i 1
  have hf' (i) := pos_dual hv hf (y := e i) (Pi.single_nonneg.mpr zero_le_one)
  have he (y : Vec 2) : f y = f (e 0) * y 0 + f (e 1) * y 1 := by
    have hd : y 0 • e 0 + y 1 • e 1 = y := by
      funext i
      fin_cases i <;> simp [e]
    simpa [mul_comm] using (congrArg f hd.symm)
  choose q hq using fun (i : Fin 2) n =>
    exists_rat_btwn (lt_add_of_pos_right (f (e i)) (tolerance_pos n))
  choose r hr using fun i n => fraction_surj (q i n)
  let a (n : ℕ) := (r 0 n,r 1 n)
  have hr' (i n) : 0 ≤ (rat (r i n) : ℝ) := by
    rw [hr]
    exact (hf' i).trans (hq i n).1.le
  have ht (i) : Tendsto (fun n => (rat (r i n) : ℝ)) atTop (𝓝 (f (e i))) := by
    simp only [hr]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := f (e i))).add tolerance_zero)
      (fun n => (hq i n).1.le) (fun n => (hq i n).2.le)
  have hpay (y : Vec 2) : Tendsto (fun n => pay (a n) y) atTop (𝓝 (f y)) := by
    rw [he y]
    exact ((ht 0).mul_const _).add ((ht 1).mul_const _)
  have hs : ∀ᶠ n in atTop, ∀ i : Fin v.length, u < pay (a n) (point (v.get i)) :=
    eventually_all.mpr fun i => (hpay _).eventually
      (lt_mem_nhds (hf _ (poly_vertex (v.get_mem i))))
  obtain ⟨n,h₁,h₂⟩ := (hs.and ((hpay x).eventually (gt_mem_nhds hx))).exists
  obtain ⟨b,hb,hp⟩ := h (a n) (hr' 0 _) (hr' 1 _)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  exact (h₁ i).not_ge (hp.trans h₂.le)

end Slow

end Attainable
end
