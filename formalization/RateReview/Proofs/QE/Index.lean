module

public import RateReview.Proofs.QE.Sign
import Mathlib.Tactic.Ring

/-! Twice the Cauchy index, expressed by multiplicities and signs on the right.
The arithmetic recurrence permits positive pseudo-division over parameters. -/
@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


variable {p q : RP} {x : ℝ}

/-- A pole of q/p, including the case when cancellation leaves an even order pole. -/
def Pole (x : ℝ) (p q : RP) : Prop :=
  q ≠ 0 ∧ q.rootMultiplicity x < p.rootMultiplicity x

def contribution (p q : RP) (x : ℝ) := if Pole x p q then jump (p*q) x else 0

def index (p q : RP) : ℤ := ∑ x ∈ zeros p, contribution p q x

theorem contribution_outside (q : RP) (hx : x ∉ zeros p) : contribution p q x = 0 := by
  apply ite_eq_right
  intro h
  exact hx (mem_zeros.mpr (rootMultiplicity_pos'.mp (Nat.zero_le _ |>.trans_lt h.2)))

@[simp] theorem index_zero_left (q : RP) : index 0 q = 0 := by simp [index,zeros]
@[simp] theorem index_zero_right (p : RP) : index p 0 = 0 := by
  simp [index,contribution,Pole]

theorem contribution_add_swap (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    contribution p q x + contribution q p x = jump (p*q) x := by
  unfold contribution Pole
  rcases lt_trichotomy (q.rootMultiplicity x) (p.rootMultiplicity x) with h | h | h
  · simp [h,h.not_gt,hq]
  · have he : jump (p*q) x = 0 := by
      simp [jump,leftSign,rootMultiplicity_mul (mul_ne_zero hp hq),h,pow_add,← sq,
        ← pow_mul']
    simp [h,he]
  · simp [h,h.not_gt,hp,mul_comm q p]

theorem index_extend {s : Finset ℝ} (h : zeros p ⊆ s) (q : RP) :
    index p q = ∑ x ∈ s, contribution p q x :=
  Finset.sum_subset h fun _ _ hx => contribution_outside _ hx

theorem zeros_mul_left (p : RP) (hq : q ≠ 0) : zeros p ⊆ zeros (p*q) := by
  intro x hx
  obtain ⟨hp,he⟩ := mem_zeros.mp hx
  exact mem_zeros.mpr ⟨mul_ne_zero hp hq, by rw [eval_mul,he,zero_mul]⟩

theorem topSign_mul (p q : RP) : topSign (p*q) = topSign p * topSign q := by
  obtain ⟨x,h,hp,hq⟩ :=
    ((eventually_top (p*q)).and ((eventually_top p).and (eventually_top q))).exists
  rw [← h,eval_mul,sign_mul,hp,hq]

theorem botSign_mul (p q : RP) : botSign (p*q) = botSign p * botSign q := by
  obtain ⟨x,h,hp,hq⟩ :=
    ((eventually_bot (p*q)).and ((eventually_bot p).and (eventually_bot q))).exists
  rw [← h,eval_mul,sign_mul,hp,hq]

def boundary (p q : RP) : ℤ :=
  (topSign p : ℤ) * (topSign q : ℤ) - (botSign p : ℤ) * (botSign q : ℤ)

theorem index_swap (hp : p ≠ 0) (hq : q ≠ 0) :
    index p q + index q p = boundary p q := by
  have h : zeros q ⊆ zeros (p*q) := by rw [mul_comm]; exact zeros_mul_left _ hp
  rw [index_extend (zeros_mul_left p hq),index_extend h,← Finset.sum_add_distrib]
  simp only [contribution_add_swap hp hq,sum_jump,topSign_mul,botSign_mul,
    SignType.coe_mul,boundary]

/-- Adding a polynomial multiple of the denominator neither creates nor removes a
pole. At a pole, dividing by the smaller common power gives the same nonzero value. -/
theorem pole_add (hp : p ≠ 0) (h : Pole x p q) (t : RP) :
    Pole x p (q + p*t) ∧ (q+p*t).rootMultiplicity x = q.rootMultiplicity x ∧
    signRight x (q+p*t) = signRight x q := by
  let n := q.rootMultiplicity x
  obtain ⟨u,he,hu⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h.1 x
  obtain ⟨v,hv⟩ := (le_rootMultiplicity_iff hp).mp (show n+1 ≤ p.rootMultiplicity x from h.2)
  let a := X - C x
  let z := u + a * (v*t)
  have hx : u.eval x ≠ 0 := mt dvd_iff_isRoot.mpr hu
  have hz : z.eval x = u.eval x := by simp [z,a]
  have hz₀ : z.eval x ≠ 0 := hz ▸ hx
  have hz' : z ≠ 0 := fun h => hz₀ (by rw [h,eval_zero])
  have he' : q+p*t = a^n * z := by
    calc
      _ = a^n * u + a^(n+1)*v*t := by rw [hv]; exact congrArg (· + a^(n+1)*v*t) he
      _ = _ := by unfold z; ring
  have hq' : q+p*t ≠ 0 := by
    rw [he']; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hz'
  have hm : (q+p*t).rootMultiplicity x = n := by
    rw [he',rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hz'),
      rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero hz₀,add_zero]
  refine ⟨⟨hq',hm.trans_lt h.2⟩,hm,?_⟩
  rw [he',signRight_mul,signRight_X_sub_C_pow,one_mul,signRight_of_eval_ne_zero hz₀,hz]
  conv_rhs => rw [he,signRight_mul,signRight_X_sub_C_pow,one_mul,signRight_of_eval_ne_zero hx]

theorem contribution_add (hp : p ≠ 0) (q t : RP) (x : ℝ) :
    contribution p (q+p*t) x = contribution p q x := by
  unfold contribution
  by_cases h : Pole x p q
  · obtain ⟨hpole,hm,hs⟩ := pole_add hp h t
    rw [ite_eq_left hpole,ite_eq_left h]
    simp only [jump,leftSign,rootMultiplicity_mul (mul_ne_zero hp hpole.1),
      rootMultiplicity_mul (mul_ne_zero hp h.1),hm,signRight_mul,hs]
  · have h' : ¬ Pole x p (q+p*t) := by
      intro h'
      have he := (pole_add hp h' (-t)).1
      simp only [mul_neg,add_neg_cancel_right] at he
      exact h he
    rw [ite_eq_right h,ite_eq_right h']

theorem index_add (p q t : RP) : index p (q+p*t) = index p q := by
  by_cases hp : p = 0
  · simp [hp]
  exact Finset.sum_congr rfl fun x _ => contribution_add hp q t x

theorem index_scale (p q : RP) {c : ℝ} (hc : 0 < c) :
    index p (C c * q) = index p q := by
  unfold index
  apply Finset.sum_congr rfl
  intro x _
  have he : Pole x p (C c * q) ↔ Pole x p q := by
    simp [Pole,rootMultiplicity_C_mul hc.ne',hc.ne']
  simp only [contribution,he]
  rw [show p * (C c * q) = C c * (p*q) by ring]
  simp [jump,leftSign,rootMultiplicity_C_mul hc.ne',signRight_C_mul,sign_pos hc]

theorem index_reduce (p q t : RP) {c : ℝ} (hc : 0 < c) :
    index p (C c * q - t*p) = index p q := by
  rw [show C c*q - t*p = C c*q + p*(-t) by ring,index_add,index_scale _ _ hc]

theorem derivative_at_root (hx : x ∈ zeros p) : derivative p ≠ 0 := by
  obtain ⟨hp,he⟩ := mem_zeros.mp hx
  have h := signRight_derivative_mul hp he
  intro hz
  simp [hz] at h

theorem contribution_derivative (hx : x ∈ zeros p) (q : RP) :
    contribution p (derivative p * q) x = 2 * (sign (q.eval x) : ℤ) := by
  have hd := derivative_at_root hx
  obtain ⟨hp,he⟩ := mem_zeros.mp hx
  have hn := (rootMultiplicity_pos hp).mpr he
  have hm := derivative_rootMultiplicity_of_root (show IsRoot p x from he)
  by_cases hq : q.eval x = 0
  · have hno : ¬ Pole x p (derivative p * q) := by
      rintro ⟨hu,hl⟩
      have hq' := (rootMultiplicity_pos (right_ne_zero_of_mul hu)).mpr hq
      rw [rootMultiplicity_mul hu,hm] at hl
      omega
    simp [contribution,hno,hq]
  have hq' : q ≠ 0 := fun h => hq (by rw [h,eval_zero])
  have he' : (derivative p * q).rootMultiplicity x = p.rootMultiplicity x - 1 := by
    rw [rootMultiplicity_mul (mul_ne_zero hd hq'),hm,rootMultiplicity_eq_zero hq,add_zero]
  have hpo : Pole x p (derivative p * q) := ⟨mul_ne_zero hd hq',by omega⟩
  have hs : signRight x (p * (derivative p * q)) = sign (q.eval x) := by
    rw [← mul_assoc,mul_comm p,signRight_mul,signRight_derivative_mul hp he,
      one_mul,signRight_of_eval_ne_zero hq]
  have heven : p.rootMultiplicity x + (p.rootMultiplicity x-1) =
      2*(p.rootMultiplicity x-1) + 1 := by omega
  rw [contribution,ite_eq_left hpo,jump,leftSign,hs,rootMultiplicity_mul (mul_ne_zero hp hpo.1),
    he',heven,pow_succ,pow_mul]
  simp [two_mul,sub_eq_add_neg]

/-- Sturm–Tarski query, with the factor two kept on both sides to work in integers. -/
theorem tarski_query (p q : RP) :
    index p (derivative p * q) = 2 * ∑ x ∈ zeros p, (sign (q.eval x) : ℤ) := by
  rw [index,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => contribution_derivative hx q

end Attainable.QE
end
