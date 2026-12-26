module

public import RateReview.Proofs.Range.Necessary

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


def u (j : ℕ) := 1/4 + tolerance (j+4)
def curve (x : ℝ) : Vec 2 := fun i => if i = 0 then x else (1-x)^2
def z (j : ℕ) := curve (u j)
def tip := curve (1/4)
def tipCode : RatVec 2 := fun i => if i = 0 then epsF 2 else dyad 9 4
def offset (j k : ℕ) : Vec 2 := fun i => z j i + tolerance k
def shift (j k : ℕ) : RatVec 2 := fun i =>
  let v := addF (epsF 2) (epsF (j+4))
  let w := addF (natF 1) (negF v)
  addF (if i = 0 then v else mulF w w) (epsF k)

def stage (j s : ℕ) := 2*j+13+s
def gap (j : ℕ) := tolerance (2*j+10)

@[fun_prop] theorem pr_stage : Primrec (fun t : ℕ × ℕ => stage t.1 t.2) := by
  unfold stage
  fun_prop

@[fun_prop] theorem pr_shift : Primrec (fun t : ℕ × ℕ => shift t.1 t.2) := by
  apply pr_vec
  intro i
  unfold shift
  dsimp only
  by_cases hi : i = 0 <;> simp only [hi,ite_true,ite_false] <;> fun_prop

@[simp] theorem point_tip : point tipCode = tip := by
  funext i
  simp only [point,tipCode,tip,curve]
  split <;> simp <;> norm_num [tolerance]

@[simp] theorem point_shift (j k : ℕ) : point (shift j k) = offset j k := by
  funext i
  change (rat (shift j k i) : ℝ) = _
  simp only [shift,offset,z,curve,u]
  split <;> simp [show tolerance 2 = 1/4 by norm_num [tolerance],sq,sub_eq_add_neg]

theorem tol_down : Antitone tolerance := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem tol_half (k : ℕ) : tolerance (k+1) = tolerance k / 2 := by
  rw [tolerance,tolerance,pow_succ,div_mul_eq_div_div]

theorem u_bounds (j : ℕ) : 1/4 < u j ∧ u j ≤ 5/16 := by
  have ht := tol_down (show 4 ≤ j+4 by omega)
  norm_num [show tolerance 4 = 1/16 by norm_num [tolerance]] at ht
  unfold u
  exact ⟨lt_add_of_pos_right _ (tolerance_pos _),by linarith⟩

theorem curve_bounds {x : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 5/16) (i : Fin 2) :
    0 < curve x i ∧ curve x i ≤ 9/16 := by
  unfold curve
  split
  · constructor <;> linarith
  · constructor <;> nlinarith

theorem z_bounds (j : ℕ) (i : Fin 2) : 0 < z j i ∧ z j i ≤ 9/16 :=
  curve_bounds (u_bounds j).1.le (u_bounds j).2 _

theorem z_box (j : ℕ) : z j ∈ slowBox := by
  intro i
  norm_num
  exact ⟨(z_bounds j i).1.le,by linarith [(z_bounds j i).2]⟩

theorem offset_box (j k : ℕ) (hk : 3 ≤ k) : offset j k ∈ slowBox := by
  intro i
  have he := tol_down hk
  rw [show tolerance 3 = 1/8 by norm_num [tolerance]] at he
  have hz := z_bounds j i
  norm_num [offset]
  constructor <;> linarith [tolerance_pos k]

theorem offset_pos (j s : ℕ) : PositiveBelow (7/8) (offset j (stage j s)) := by
  intro i
  have h := offset_box j (stage j s) (by unfold stage; omega) i
  norm_num at h ⊢
  refine ⟨add_pos (z_bounds j i).1 (tolerance_pos _),by linarith⟩

theorem tip_pos : PositiveBelow (7/8) tip := by
  intro i
  have h := curve_bounds (x := 1/4) le_rfl (by norm_num) i
  norm_num [tip]
  exact ⟨h.1,by linarith [h.2]⟩

theorem tol_add (m n : ℕ) : tolerance (m+n) = tolerance m * tolerance n := by
  simp [tolerance,pow_add,mul_comm]

theorem dyadic_z (j : ℕ) : Dyadic (z j) := by
  have he : (2:ℝ)^(j+2) * tolerance (j+4) = 1/4 := by
    rw [show j+4 = j+2+2 by omega,tol_add,← mul_assoc]
    simp [tolerance]
    norm_num
  intro i
  unfold z curve
  split
  · refine ⟨2^(j+2)+1,j+4,?_⟩
    push_cast
    unfold u
    rw [add_mul,he,one_mul]
  · refine ⟨(3*2^(j+2)-1)^2,(j+4)+(j+4),?_⟩
    push_cast
    rw [tol_add,← sq,← mul_pow]
    congr 1
    unfold u
    rw [sub_mul,mul_assoc,he]
    ring

theorem gap_eq (j : ℕ) : gap j = tolerance (j+5)^2 := by
  rw [gap,show 2*j+10 = j+5+(j+5) by omega,tol_add,sq]

theorem gap_large (j s : ℕ) : 3 * tolerance (stage j s) ≤ gap j := by
  have he := tol_down (show 2*j+10+3 ≤ stage j s by unfold stage; omega)
  rw [tol_add,show tolerance 3 = 1/8 by norm_num [tolerance]] at he
  unfold gap
  linarith [tolerance_pos (2*j+10)]

theorem site_diff (i j : ℕ) (h : i ≠ j) :
    gap j ≤ (u i - u j)^2 := by
  rw [gap_eq]
  have hh : tolerance (j+5) = tolerance (j+4) / 2 := tol_half _
  have ha := tolerance_pos (j+4)
  unfold u
  rcases lt_or_gt_of_ne h with hl|hl
  · have he := tol_down (show i+4+1 ≤ j+4 by omega)
    rw [tol_half (i+4)] at he
    exact pow_le_pow_left₀ (tolerance_pos _).le (by linarith) _
  · have he := tol_down (show j+5 ≤ i+4 by omega)
    rw [← neg_sq (_-_),neg_sub]
    exact pow_le_pow_left₀ (tolerance_pos _).le (by linarith) _

theorem tip_diff (j : ℕ) : gap j ≤ (1/4 - u j)^2 := by
  rw [gap_eq,← neg_sq (_-_),neg_sub,u,add_sub_cancel_left]
  exact pow_le_pow_left₀ (tolerance_pos _).le (tol_down (by omega)) _

end Slow

end Attainable
end
