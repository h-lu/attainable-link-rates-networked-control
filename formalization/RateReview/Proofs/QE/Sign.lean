module

public import Mathlib.Analysis.Polynomial.SignRight
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

/-! Sign jumps of a univariate real polynomial. Their sum is the difference of
the signs at the two ends of the line, with multiple roots counted just once. -/
@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE

abbrev RP := ℝ[X]

def zeros (p : RP) : Finset ℝ := p.roots.toFinset

theorem mem_zeros {x : ℝ} {p : RP} : x ∈ zeros p ↔ p ≠ 0 ∧ p.eval x = 0 := by
  rw [zeros,Multiset.mem_toFinset,mem_roots']
  rfl

def topSign (p : RP) : SignType := sign p.leadingCoeff
def botSign (p : RP) : SignType := sign p.leadingCoeff * (-1) ^ p.natDegree

theorem equivalent_sign {l : Filter ℝ} {f g : ℝ → ℝ} {s : SignType}
    (he : Asymptotics.IsEquivalent l f g) (hg : ∀ᶠ x in l, sign (g x) = s) :
    ∀ᶠ x in l, sign (f x) = s := by
  rcases s.trichotomy with rfl | rfl | rfl
  · simp only [sign_eq_neg_one_iff] at hg ⊢
    exact he.eventually_neg hg
  · simp only [sign_eq_zero_iff] at hg ⊢
    filter_upwards [he.eventually_nonpos (hg.mono fun _ h => h.le),
      he.eventually_nonneg (hg.mono fun _ h => h.ge)] with x h₁ h₂
    exact le_antisymm h₁ h₂
  · simp only [sign_eq_one_iff] at hg ⊢
    exact he.eventually_pos hg

theorem eventually_top (p : RP) : ∀ᶠ x in atTop, sign (p.eval x) = topSign p := by
  apply equivalent_sign p.isEquivalent_atTop_lead
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [sign_mul,sign_pow,sign_pos hx,one_pow,mul_one]
  rfl

theorem eventually_bot (p : RP) : ∀ᶠ x in atBot, sign (p.eval x) = botSign p := by
  apply equivalent_sign p.isEquivalent_atBot_lead
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [sign_mul,sign_pow,sign_neg hx]
  rfl

def leftSign (x : ℝ) (p : RP) : SignType :=
  (-1) ^ p.rootMultiplicity x * signRight x p

theorem eventually_left (x : ℝ) (p : RP) :
    ∀ᶠ y in 𝓝[<] x, sign (p.eval y) = leftSign x p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [leftSign]
  obtain ⟨u,he,hu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have hx : u.eval x ≠ 0 := mt dvd_iff_isRoot.mpr hu
  have hnr := (continuousAt_sign_of_ne_zero hx).tendsto.comp (u.continuous.tendsto x)
  rw [nhds_discrete SignType,tendsto_pure] at hnr
  have hr : signRight x p = sign (u.eval x) := by
    conv_lhs => rw [he,signRight_mul,signRight_X_sub_C_pow,one_mul,signRight_of_eval_ne_zero hx]
  filter_upwards [eventually_mem_nhdsWithin,hnr.filter_mono nhdsWithin_le_nhds] with y hy hy'
  change y < x at hy
  change sign (u.eval y) = _ at hy'
  unfold leftSign
  rw [hr]
  conv_lhs => rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sign_mul,sign_pow,
    sign_neg (sub_neg.mpr hy),hy']

def jump (p : RP) (x : ℝ) : ℤ := (signRight x p : ℤ) - (leftSign x p : ℤ)

theorem jump_of_not_mem {p : RP} {x : ℝ} (hx : x ∉ zeros p) : jump p x = 0 := by
  have hm : p.rootMultiplicity x = 0 := by
    by_contra! hh
    exact hx (mem_zeros.mpr (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hh)))
  simp [jump,leftSign,hm]

theorem eventually_right_regular (x : ℝ) (p : RP) :
    ∀ᶠ y in 𝓝[≠] x, signRight y p = sign (p.eval y) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  filter_upwards [(eventually_eval_ne_zero_codiscrete hp).filter_mono
    (nhdsNE_le_codiscrete x)] with y hy
  exact signRight_of_eval_ne_zero hy

/-- The partial jump sum through x. -/
def jumpsThrough (p : RP) (x : ℝ) : ℤ :=
  ∑ r ∈ zeros p, if r ≤ x then jump p r else 0

theorem sign_correction (p : RP) :
    IsLocallyConstant fun x => (signRight x p : ℤ) - jumpsThrough p x := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hd : ∀ᶠ y in 𝓝 x, ∀ r ∈ zeros p, r ≠ x → (r ≤ y ↔ r ≤ x) := by
    apply (eventually_all_finset _).mpr
    intro r _
    rcases lt_trichotomy r x with h | rfl | h
    · filter_upwards [lt_mem_nhds h] with y hy _
      exact iff_of_true (le_of_lt hy) h.le
    · exact Eventually.of_forall fun _ h => (h rfl).elim
    · filter_upwards [gt_mem_nhds h] with y hy _
      exact iff_of_false (not_le.mpr hy) (not_le.mpr h)
  rw [← nhdsNE_sup_pure,← nhdsLT_sup_nhdsGT,eventually_sup,eventually_sup]
  refine ⟨⟨?_,?_⟩,eventually_pure.mpr rfl⟩
  · filter_upwards [eventually_mem_nhdsWithin,hd.filter_mono nhdsWithin_le_nhds,
      (eventually_right_regular x p).filter_mono (nhdsLT_le_nhdsNE x),
      eventually_left x p] with y hy hdy hreg hs
    change y < x at hy
    have hdiff : jumpsThrough p x - jumpsThrough p y = jump p x := by
      unfold jumpsThrough
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ r ∈ zeros p, if r = x then jump p r else 0 := by
          apply Finset.sum_congr rfl
          intro r hr
          by_cases he : r = x
          · subst r; simp [hy.not_ge]
          · simp [he,hdy r hr he]
        _ = _ := by
          rw [Finset.sum_ite_eq']
          split
          · rfl
          · next hn => exact (jump_of_not_mem hn).symm
    rw [hreg,hs]
    unfold jump at hdiff
    omega
  · filter_upwards [eventually_mem_nhdsWithin,hd.filter_mono nhdsWithin_le_nhds,
      (eventually_right_regular x p).filter_mono (nhdsGT_le_nhdsNE x),
      eventually_sign_eq_signRight x p] with y hy hdy hreg hs
    change x < y at hy
    rw [hreg,hs]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    by_cases he : r = x
    · subst r; simp [hy.le]
    · simp [hdy r hr he]

theorem sum_jump (p : RP) :
    ∑ r ∈ zeros p, jump p r = (topSign p : ℤ) - (botSign p : ℤ) := by
  obtain ⟨a,ha,ha'⟩ := ((eventually_bot p).and ((eventually_all_finset (zeros p)).mpr
    (fun r _ => eventually_lt_atBot r))).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_top p).and ((eventually_all_finset (zeros p)).mpr
    (fun r _ => eventually_gt_atTop r))).exists
  have h : ∀ z, z ∉ zeros p → signRight z p = sign (p.eval z) := by
    intro z hz
    by_cases hp : p = 0
    · simp [hp]
    exact signRight_of_eval_ne_zero fun he => hz (mem_zeros.mpr ⟨hp,he⟩)
  have he := (sign_correction p).apply_eq_of_preconnectedSpace b a
  have h₁ : jumpsThrough p a = 0 := Finset.sum_eq_zero fun r hr =>
    ite_eq_right (ha' _ hr).not_ge
  have h₂ : jumpsThrough p b = ∑ r ∈ zeros p, jump p r :=
    Finset.sum_congr rfl fun r hr => ite_eq_left (hb' _ hr).le
  rw [h _ (fun hm => lt_irrefl _ (hb' _ hm)),h _ (fun hm => lt_irrefl _ (ha' _ hm)),
    ha,hb,h₁,h₂] at he
  omega

end Attainable.QE
end
