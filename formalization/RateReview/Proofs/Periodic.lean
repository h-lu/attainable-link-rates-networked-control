module

public import RateReview.Proofs.Machines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact worst-window rates of ultimately periodic clocks, including their transient. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

variable {c : ℕ → ℝ} {k m : ℕ} {M : ℝ}

theorem periodic_block (h : ∀ t ≥ k, c (t+m) = c t) (a : ℕ) (ha : k ≤ a) :
    blockCost c a m = blockCost c k m := by
  induction a, ha using Nat.le_induction with
  | base => rfl
  | succ a ha ih =>
    have he := blockCost_add c a 1 m
    rw [add_comm 1 m, blockCost_add c a m 1, blockCost_one, blockCost_one,
      h a ha, ih, add_comm] at he
    exact (add_left_cancel he).symm

theorem periodic_multiple (h : ∀ t ≥ k, c (t+m) = c t) (j : ℕ) :
    blockCost c k (j*m) = j * blockCost c k m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, blockCost_add, ih, periodic_block h _ (Nat.le_add_right k _),
      Nat.cast_succ, add_mul, one_mul]

theorem periodic_lower (h₀ : ∀ t, 0 ≤ c t) (hM : ∀ t, c t ≤ M)
    (hm : 0 < m) (h : ∀ t ≥ k, c (t+m) = c t) : average c k m ≤ longRate c := by
  by_contra! hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_average_lt h₀ hM hi)
  have hj : 0 < ((N+1 : ℕ) : ℝ) := by positivity
  have hn : N ≤ (N+1)*m :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm)
  have hx := hN _ hn k
  unfold average at hx
  rw [periodic_multiple h, Nat.cast_mul, mul_div_mul_left _ _ hj.ne'] at hx
  exact (lt_irrefl _ hx)

theorem periodic_excess (h₀ : ∀ t, 0 ≤ c t) (hM : ∀ t, c t ≤ M)
    (hm : 0 < m) (h : ∀ t ≥ k, c (t+m) = c t) (a n : ℕ) :
    blockCost c a n ≤ n * average c k m + ((k : ℝ) + m)*M := by
  have hM₀ := (h₀ 0).trans (hM 0)
  have hb : ∀ b ≥ k, blockCost c b m ≤ (m : ℝ) * average c k m := by
    intro b hb
    rw [periodic_block h b hb, average, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
  have htail := repeated_block_le hM₀ hM (average_nonneg h₀ k m) hm _ hb (a+k) n
    (Nat.le_add_left _ _)
  have hn : 0 ≤ blockCost c (a+n) k := Finset.sum_nonneg fun i _ => h₀ _
  have he := blockCost_add c a n k
  rw [add_comm n k, blockCost_add c a k n] at he
  linarith [blockCost_le hM a k]

theorem periodic_rate (h₀ : ∀ t, 0 ≤ c t) (hM : ∀ t, c t ≤ M)
    (hm : 0 < m) (h : ∀ t ≥ k, c (t+m) = c t) : longRate c = average c k m :=
  le_antisymm
    (longRate_le_of_excess h₀ hM (fun a n _ => periodic_excess h₀ hM hm h a n))
    (periodic_lower h₀ hM hm h)

variable {p : Plant} {s : Protocol p} {R : Budget p} {τ : Row}

theorem FiniteState.excess (hs : FiniteState s) (hl : Legal p s) (hr : Meets s R) :
    ∃ B : ℝ, 0 ≤ B ∧ Bucket s R B := by
  choose a n hn h using fun e => (hs.1 e).periodic
  let b (e : Edge p) := ((a e : ℝ) + n e)*Real.logb 2 (peak p e : ℝ)
  obtain ⟨B,hB⟩ := (finite_range b).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro e i j _
  have hc : ∀ t ≥ a e, cost s e (t + n e) = cost s e t := by
    intro t ht
    simp only [cost, h e t ht]
  have hmean := (periodic_lower (hl.cost_nonneg e) (hl.cost_le e) (hn e) hc).trans (hr.2 e)
  exact (periodic_excess (hl.cost_nonneg e) (hl.cost_le e) (hn e) hc i j).trans
    (add_le_add (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg j))
      ((hB (mem_range_self e)).trans (le_max_right _ _)))

theorem Safe.legal (hs : Safe p τ s) : Legal p s := by
  obtain ⟨_,_,h⟩ := hs
  exact h.1

theorem FiniteState.allKinds (hs : FiniteState s) (hp : Valid p)
    (hl : Legal p s) (hr : Meets s R) (X : Kind) : OfKind X s R := by
  obtain ⟨_,_,hb⟩ := hs.excess hl hr
  cases X with
  | A => trivial
  | C => exact hs.algorithmic hp
  | D => exact hb.computable_kind (hs.algorithmic hp)
  | S => exact hs

theorem region_finite_subset (hp : Valid p) (X : Kind) :
    region p τ .S ⊆ region p τ X := by
  rintro _ ⟨s,h,hr,hs⟩
  exact ⟨s,h,hr,FiniteState.allKinds hs hp h.legal hr X⟩

end Attainable
end
