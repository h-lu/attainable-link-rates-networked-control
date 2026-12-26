module

public import RateReview.Proofs.Slow.Test

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


open scoped Topology

def active (A : BoundArray) (j s : ℕ) := ∀ r < s, ¬ stop A j r

def sites (A : BoundArray) : Set (Vec 2) :=
  {x | x = tip ∨ ∃ j s, active A j s ∧ x = offset j (stage j s)}

def body (A : BoundArray) := envelope (sites A)

theorem c_active {A : BoundArray} (hA : Computable A) :
    ComputablePred (fun t : ℕ × ℕ => active A t.1 t.2) :=
  by
  have h := Effective.preimage (f := fun t : (ℕ × ℕ) × ℕ => (t.1.1,t.2)) (c_stop hA)
    (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  unfold active
  exact c_forall (n := fun t : ℕ × ℕ => t.2) (P := fun t r => ¬ stop A t.1 r) Computable.snd h.not

def slope (j : ℕ) := 2*(1-u j)
def L (j : ℕ) (x : Vec 2) : ℝ := slope j * x 0 + x 1

theorem slope_pos (j : ℕ) : 0 < slope j := by
  unfold slope
  linarith [(u_bounds j).2]

theorem slope_lt (j : ℕ) : slope j < 2 := by
  unfold slope
  linarith [(u_bounds j).1]

theorem level (j : ℕ) (x : ℝ) :
    L j (curve x) = L j (z j) + (x-u j)^2 := by
  simp [L,z,curve,slope]
  ring

theorem level_offset (j i k : ℕ) :
    L j (offset i k) = L j (z i) + (slope j+1) * tolerance k := by
  simp only [L,offset]
  ring

variable {A : BoundArray} {j s : ℕ}

theorem extend_lower {f : Vec 2 → ℝ} {d : ℝ} (hc : Continuous f) (hm : Monotone f)
    (hl : IsLinearMap ℝ f) (h : ∀ x ∈ sites A, d ≤ f x) :
    ∀ x ∈ body A, d ≤ f x :=
  fun _ hx => envelope_min (U := {x | d ≤ f x}) (fun x => h x)
    (isClosed_le continuous_const hc) (fun _ _ hxy hx => le_trans hx (hm hxy))
    (convex_halfSpace_ge hl d) hx

theorem L_mono (j : ℕ) : Monotone (L j) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (h 0) (slope_pos j).le) (h 1)

theorem L_linear (j : ℕ) : IsLinearMap ℝ (L j) := by
  constructor <;> intros <;> simp [L] <;> ring

theorem level_sites (j : ℕ) {x : Vec 2} (hx : x ∈ sites A) :
    (L j (z j) + gap j ≤ L j x ∧ ∀ i, 0 ≤ x i) ∨
    ∃ r, active A j r ∧ x = offset j (stage j r) := by
  rcases hx with rfl | ⟨i,r,hr,rfl⟩
  · left
    exact ⟨by rw [tip,level]; exact add_le_add_right (tip_diff j) _,
      fun i => (tip_pos i).1.le⟩
  · by_cases hi : i = j
    · subst i; exact .inr ⟨r,hr,rfl⟩
    left
    refine ⟨?_,fun k => (offset_pos i r k).1.le⟩
    rw [level_offset,show z i = curve (u i) from rfl,level]
    exact (add_le_add_right (site_diff _ _ hi) _).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith [slope_pos j]) (tolerance_pos _).le))

theorem stopped (hs : stop A j s) : offset j (stage j s+1) ∉ body A := by
  intro hx
  have h : ∀ x ∈ sites A, L j (offset j (stage j s)) ≤ L j x := by
    intro x h
    rw [level_offset]
    rcases level_sites j h with ⟨hl,_⟩ | ⟨r,hr,rfl⟩
    · have he := mul_le_mul_of_nonneg_right
        (show slope j+1 ≤ 3 by linarith [slope_lt j]) (tolerance_pos (stage j s)).le
      exact le_trans (add_le_add_right (he.trans (gap_large j s)) _) hl
    have hr' : r ≤ s := le_of_not_gt fun h => hr s h hs
    rw [level_offset]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (tol_down (by unfold stage; omega))
      (by linarith [slope_pos j])) _
  have he := extend_lower (by unfold L; fun_prop) (L_mono _) (L_linear _) h _ hx
  rw [level_offset,level_offset,tol_half] at he
  nlinarith [mul_pos (slope_pos j) (tolerance_pos (stage j s)),tolerance_pos (stage j s)]

theorem exposed (hs : ∀ s, ¬ stop A j s) : ExposedAt (body A) (z j) := by
  have hz : z j ∈ body A := by
    have ht : Tendsto (fun s => offset j (stage j s)) atTop (𝓝 (z j)) := by
      have he := tolerance_zero.comp (tendsto_atTop_mono (g := stage j)
        (fun i => show i ≤ stage j i by unfold stage; omega) tendsto_id)
      apply tendsto_pi_nhds.mpr
      intro i
      simpa [offset] using (tendsto_const_nhds (x := z j i)).add he
    exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun s =>
      envelope_contains _ (Or.inr ⟨j,s,fun i _ => hs i,rfl⟩))
  refine ⟨hz,fun i => if i = 0 then slope j else 1,fun x hx hne => ?_⟩
  simp only [Fin.sum_univ_two,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,one_mul]
  change L j (z j) < L j x
  have hg : 0 < gap j := tolerance_pos _
  by_contra! h
  have hc (i : Fin 2) : z j i ≤ x i := by
    let f := fun y : Vec 2 => L j y + gap j * y i
    have hm : Monotone f := fun _ _ h => add_le_add (L_mono j h)
      (mul_le_mul_of_nonneg_left (h i) hg.le)
    have hl : IsLinearMap ℝ f := by
      constructor <;> intros <;> simp [f,L] <;> ring
    have h' : ∀ y ∈ sites A, f (z j) ≤ f y := by
      intro y hy
      rcases level_sites j hy with ⟨h₁,h₂⟩|⟨r,_,rfl⟩
      · unfold f
        linarith [mul_le_of_le_one_right hg.le (show z j i ≤ 1 by linarith [(z_bounds j i).2]),
          mul_nonneg hg.le (h₂ i)]
      · exact hm (fun k => le_add_of_nonneg_right (tolerance_pos _).le)
    have he := extend_lower (by unfold f L; fun_prop) hm hl h' _ hx
    unfold f at he
    exact le_of_mul_le_mul_left (by linarith) hg
  apply hne
  have he := mul_le_mul_of_nonneg_left (hc 0) (slope_pos j).le
  unfold L at h
  funext i
  fin_cases i
  · change x 0 = z j 0
    exact (le_of_mul_le_mul_left (by linarith [hc 1]) (slope_pos j)).antisymm (hc 0)
  · exact le_antisymm (by change x 1 ≤ z j 1; linarith) (hc 1)

theorem obstruction (A : BoundArray) : Obstruction A (body A) := by
  intro p g τ hr
  obtain ⟨j,v,rfl,he⟩ := assigned p g τ
  have h : ∀ s, ¬ stop A j s := by
    intro s hs
    have hr' := test_region hr.1 (height_pos A j s) ((he A s).mp hs)
    rw [point_shift] at hr'
    have hm : offset j (stage j s+1) ∈ slowBox ∩ body A := by
      rw [← hr.2]
      exact ⟨offset_box _ _ (by unfold stage; omega),subset_closure hr'⟩
    exact stopped hs hm.2
  have hex := exposed h
  refine ⟨z j,⟨z_box j,hex.1⟩,dyadic_z j,hex,fun a ha N hN i => ⟨stage j i+1,?_⟩⟩
  intro k hk
  obtain ⟨s,hsi,rfl⟩ : ∃ s, i ≤ s ∧ k = stage j s+1 := by
    unfold stage at *
    exact ⟨k-(2*j+14),by omega,by omega⟩
  apply lt_of_le_of_lt (le_height A hsi)
  exact lt_of_not_ge fun hle => h s ((he A s).mpr (test_of_bound hr.1 ha.1 hN (by omega) hle))

end Slow

end Attainable
end
