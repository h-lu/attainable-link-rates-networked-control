module

public import RateReview.Proofs.Single.Margin

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score

open Cell

variable {I A : Type} [Fintype I] {g : Net} (D : Machine I A (1/4)) (B : Body I) (L : Link g)

variable {ε d : ℝ} {n : ℕ} {x y : Space I} {u : Site g → Cmd A}

theorem raw_split (a : ℝ) (ha : |a| ≤ 150) :
    |10*a - sign (decide (0 ≤ a)) * 1000| ≤ 1000 := by
  have hh := abs_le.mp ha
  rw [abs_le]
  by_cases h : 0 ≤ a
  · simp [sign,h]; linarith
  · simp [sign,h]; constructor <;> linarith

theorem perturb_pair {a b c d r : ℝ} (ha : |a-c| ≤ r) (hb : |b-d| ≤ r) :
    |a-b| ≤ |c-d| + 2*r := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [le_abs_self (c-d),neg_le_abs (c-d)]

theorem perturb_single {a c r : ℝ} (ha : |a-c| ≤ r) : |a| ≤ |c| + r := by
  simpa [add_comm] using (abs_sub_le a c 0).trans (add_le_add ha le_rfl)

theorem active_depth (hx : B.ok x) (he : ε ≤ slack)
    (hm : (u L.src).1 ≠ none) (hz : (u L.dst).2 = decide (0 ≤ x fresh))
    (hy : Cube (1+ε) (transition (plan D B L) n x u) y)
    (hp : ∀ i, |payload y i| ≤ 4) : Deep (plan D B L) n y := by
  intro z ht
  have h : Cube (2+slack) (transition (plan D B L) n x u) z :=
    (hy.add ht).mono (by linarith)
  have ha : |z fresh - 0| ≤ 2+slack := h fresh
  have hb : |z raw - 10*x fresh| ≤ 2+slack := by
    simpa only [transition,plan,home,rule,ite_eq_right hm] using h raw
  have hq : |z quote - sign (u L.dst).2 * 1000| ≤ 2+slack := h quote
  have hd : |z mark - 0| ≤ 2+slack := by
    simpa only [transition,plan,home,rule,ite_eq_right hm] using h mark
  apply B.active
  refine ⟨by rwa [sub_zero] at ha,?_,?_,by rwa [sub_zero] at hd,fun i => ?_⟩
  · have h' := perturb_pair hb hq
    rw [hz] at h'
    linarith [raw_split _ (B.small x hx)]
  · have h' := perturb_single hq
    rw [abs_mul,abs_sign,abs_of_pos (by norm_num : (0:ℝ)<1000)] at h'
    linarith
  · have h' := perturb_single (ht (store i))
    have hw : |y (store i)| ≤ 4 := hp i
    linarith

theorem terminal_depth (hl : ∀ z : Space I, Last z d ε → B.ok z)
    (hm : (u L.src).1 = none) (hx : ∀ i, |payload x i| ≤ 4)
    (hs : dot D.minus (payload x) ≤ -d)
    (hy : Cube (1+ε) (transition (plan D B L) n x u) y) :
    Deep (plan D B L) n y := by
  intro z ht
  have h : Cube (2+ε) (transition (plan D B L) n x u) z :=
    (hy.add ht).mono (by linarith)
  have ha : |z fresh - 0| ≤ 2+ε := h fresh
  have hb : |z raw - 0| ≤ 2+ε := by
    simpa only [transition,plan,home,rule,ite_eq_left hm] using h raw
  have hq : |z quote - sign (u L.dst).2 * 1000| ≤ 2+ε := h quote
  have hd : |z mark - (10 + dot D.minus (payload x))| ≤ 2+ε := by
    simpa only [transition,plan,home,rule,ite_eq_left hm] using h mark
  have hr := perturb_single hq
  rw [abs_mul,abs_sign,abs_of_pos (by norm_num : (0:ℝ)<1000)] at hr
  apply hl
  refine ⟨by rwa [sub_zero] at ha,?_,by linarith,?_,fun i => ?_⟩
  · have hh := perturb_pair hb hq
    rw [zero_sub,abs_neg,abs_mul,abs_sign,abs_of_pos (by norm_num : (0:ℝ)<1000)] at hh
    linarith
  · have h' := dot_abs D.minus_nonneg D.minus_sum (by norm_num : (0:ℝ) ≤ 4) hx
    norm_num at h'
    have hh := perturb_single hd
    rw [abs_of_nonneg (by linarith [(abs_le.mp h').1] : 0 ≤ 10 + dot D.minus (payload x))] at hh
    linarith
  · have hh : |z (store i) - -2| ≤ 2+ε := by
      simpa only [transition,plan,home,rule,hm,storeRule] using h (store i)
    have hv := perturb_single hh
    norm_num at hv
    linarith

end Single

end Attainable
end
