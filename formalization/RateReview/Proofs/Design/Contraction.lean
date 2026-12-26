module

public import RateReview.Proofs.Design.Dependency

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Design
open Effective


variable {I U : Type} [Fintype I] [Fintype U] {g : Net} {D : Plan g I U}
    {l : I → ℕ} {b : I → ℝ} {n P : ℕ} {p : Plant}

theorem damped_estimate (hd : Ready D) (h : Damped D n b l) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i a x y, Bound b x → Bound b y → ∀ r : ℝ, 0 ≤ r →
      (∀ j, |x j - y j| ≤ M^(l j)*r) →
      |D.rule i a n x - D.rule i a n y| ≤ M^(l i) * (3/4*r) := by
  obtain ⟨C,hC,hc⟩ := hd.regular n b
  let M := 4*C
  have hM : 1 ≤ M := by unfold M; linarith
  have hp : 0 < M := one_pos.trans_le hM
  refine ⟨M,hM,fun i a x y hx hy r hr he => ?_⟩
  let z j := if l j < l i then y j else x j
  have hz : Bound b z := by intro j; unfold z; split; exact hy j; exact hx j
  have ht : 0 ≤ M^(l i)*r := by positivity
  have h₁ := hc i a x z hx hz (M^(l i)*r/M) (div_nonneg ht hp.le) (by
    intro j
    unfold z
    split
    · next hj =>
      rw [le_div_iff₀ hp]
      apply le_trans (mul_le_mul_of_nonneg_right (he j) hp.le)
      rw [mul_right_comm,← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hj) hr
    rw [sub_self,abs_zero]
    exact div_nonneg ht hp.le)
  have h₂ := h i a z y hz hy (fun j hj => ite_eq_left hj) _ ht (by
    intro j hj
    simpa [z,hj] using he j)
  have h' : C * (M^(l i)*r/M) = M^(l i)*r/4 := by
    rw [← mul_div_assoc,div_eq_div_iff hp.ne' (by norm_num)]
    unfold M
    ring
  rw [h'] at h₁
  exact le_trans (abs_sub_le _ (D.rule i a n z) _) (by linarith)

namespace Compiled

variable (h : Compiled D P n p)

theorem in_box (x : I → ℝ) : h.state x ∈ Icc (h.state (-b)) (h.state b) ↔ Bound b x := by
  constructor
  · rintro ⟨h₁,h₂⟩ i
    obtain ⟨v,j,rfl⟩ := h.coord_surj i
    exact abs_le.mpr ⟨h₁ v j,h₂ v j⟩
  · intro hx
    exact ⟨fun _ _ => (abs_le.mp (hx _)).1,fun _ _ => (abs_le.mp (hx _)).2⟩

theorem weighted_iff (M : ℝ) (hp : 0 < M) (l : I → ℕ) (x y : I → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    weighted p (h.state fun i => (M^(l i))⁻¹) (h.state x - h.state y) ≤ r ↔
      ∀ i, |x i-y i| ≤ M^(l i)*r := by
  simp only [weighted,pi_norm_le_iff_of_nonneg hr,Pi.sub_apply,Real.norm_eq_abs,state,abs_mul,
    abs_inv,abs_of_pos (pow_pos hp _),inv_mul_le_iff₀ (pow_pos hp _)]
  refine ⟨fun hh i => ?_,fun hh v j => hh _⟩
  obtain ⟨v,j,rfl⟩ := h.coord_surj i
  exact hh v j

include h in
theorem contracts [Nonempty U] (hd : Damped D n b l)
    (hb : ∀ x, D.inside n x → Bound b x) : Contracts p := by
  obtain ⟨M,hM,he⟩ := damped_estimate h.ready hd
  have hp := one_pos.trans_le hM
  refine ⟨h.state (-b),h.state b,h.state (fun i => (M^(l i))⁻¹),3/4,
    ?_,fun v j => inv_pos.mpr (pow_pos hp _),by norm_num,by norm_num,?_⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := h.state_surjective x
    exact (h.in_box x).mpr (hb _ ((h.state_mem x).mp hx))
  · intro a ha x hx y hy
    obtain ⟨x,rfl⟩ := h.state_surjective x
    obtain ⟨y,rfl⟩ := h.state_surjective y
    let r := weighted p (h.state fun i => (M^(l i))⁻¹) (h.state x - h.state y)
    have hr : 0 ≤ r := norm_nonneg _
    rw [h.update_label ha,h.update_label ha]
    apply (h.weighted_iff M hp l _ _ (mul_nonneg (by norm_num) hr)).mpr
    intro i
    exact he i _ _ _ ((h.in_box _).mp hx) ((h.in_box _).mp hy) r hr
      ((h.weighted_iff M hp l x y hr).mp le_rfl)

include h in
theorem forgets [Nonempty U] (hd : Layered D n l) : Forgets p := by
  obtain ⟨B,hB⟩ := (finite_range l).bddAbove
  refine ⟨B+1,fun a w ha x y t ht => ?_⟩
  have he (k : ℕ) (v : Vertex p) (j : Fin (dim p v)) (hj : l (h.coord v j) < k) :
      afterSteps p a w x k v j = afterSteps p a w y k v j := by
    induction k generalizing v j with
    | zero => omega
    | succ k ih =>
      let r := afterSteps p a w x k
      let s := afterSteps p a w y k
      change (update p r (a k) + w k) v j = (update p s (a k) + w k) v j
      have hh (i : I) (hi : l i < l (h.coord v j)) : h.view r i = h.view s i := by
        obtain ⟨u,b,rfl⟩ := h.coord_surj i
        have hr (z : State p) : h.view z (h.coord u b) = z u b :=
          congrFun (congrFun (h.state_view z) u) b
        rw [hr,hr]
        exact ih u b (by omega)
      rw [← h.state_view r,← h.state_view s,h.update_label (ha k),h.update_label (ha k)]
      exact congrArg (· + w k v j) (hd _ _ _ _ hh)
  funext v j
  exact he t v j (lt_of_le_of_lt (hB (mem_range_self _)) ht)

end Compiled

end Design

end Attainable
end
