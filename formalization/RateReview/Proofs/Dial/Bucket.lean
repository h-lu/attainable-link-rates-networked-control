module

public import RateReview.Proofs.Dial.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


namespace Prices
variable {P : ℕ} (R : Prices P)

variable {c : ℕ → ℝ} {j a n T : ℕ} {b : Bool}

theorem initial_cost (h : ∀ t < T, c t ≤ top P)
    (h' : ∀ t < T, (2*j ≤ t ∨ b = true) → c t ≤ bottom P)
    (hn : a+n ≤ T) : blockCost c a n ≤ n * R.budget j b + gap P := by
  have hg := separation R.high
  have hl := ((R.inside j b).1.trans (R.below _ _)).le
  cases b with
  | true =>
    apply (interval_le (m := bottom P) (fun t ht => h' _ (by omega) (.inr rfl))).trans
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  | false =>
    let k := min n (2*j-a)
    have hk : k ≤ 2*j := by unfold k; omega
    have hh : k + (n-k) = n := by unfold k; omega
    have hv : blockCost c a k ≤ k * top P :=
      interval_le fun t ht => h _ (by omega)
    have hw : blockCost c (a+k) (n-k) ≤ (n-k:ℕ) * R.budget j false := by
      apply interval_le
      intro t ht
      exact (h' _ (by omega) (.inl (by unfold k at *; omega))).trans hl
    have hm := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk : (k:ℝ) ≤ 2*j) (sub_nonneg.mpr (R.inside j false).2.le)).trans
        (R.allowance j)
    rw [← hh,blockCost_add,Nat.cast_add]
    linarith

theorem limit (h : ∀ t < T, c t ≤ top P)
    (h' : ∀ t < T, (2*j ≤ t ∨ b = true) → c t ≤ bottom P)
    (he : ∀ t, c (T+t) = R.batch j b t) :
    Limit c (R.budget j b) (gap P) := by
  have heq (a n) : blockCost c (T+a) n = blockCost (R.batch j b) a n :=
    cost_eq fun i _ => by rw [Nat.add_assoc,he]
  intro a n _
  rcases lt_or_ge a T with ha|ha
  · rcases le_or_gt (a+n) T with hn|hn
    · exact R.initial_cost h h' hn
    have hv := R.initial_cost h h' (show a+(T-a) ≤ T by omega)
    have he : blockCost c T (n-(T-a)) ≤ ((n-(T-a):ℕ):ℝ) * R.budget j b :=
      (heq 0 _).le.trans (R.prefix_batch j b _)
    rw [show n = (T-a)+(n-(T-a)) by omega,blockCost_add,Nat.cast_add,Nat.add_sub_of_le ha.le]
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [heq]
  exact R.upper_batch _ _ _ _

theorem constraint {r B : ℝ} (h : Limit c r B)
    (he : ∀ t, c (T+t) = R.batch j b t) :
    level P (R.quota j b) ≤ r := by
  have hh := h.shift T
  rw [funext he] at hh
  exact hh.forces (R.lower_batch j b)

end Prices

end Dial

end Attainable
end
