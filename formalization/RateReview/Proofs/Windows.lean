module

public import Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates for the worst-window definition of link rate (§2.2). -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

variable {p : Plant} {s : Protocol p} {c : ℕ → ℝ} {M R : ℝ}

theorem blockCost_add (c : ℕ → ℝ) (a m n : ℕ) :
    blockCost c a (m + n) = blockCost c a m + blockCost c (a+m) n := by
  simp only [blockCost, Finset.sum_range_add, add_assoc]

@[simp] theorem blockCost_zero (c : ℕ → ℝ) (a : ℕ) : blockCost c a 0 = 0 := by
  simp [blockCost]

@[simp] theorem blockCost_one (c : ℕ → ℝ) (a : ℕ) : blockCost c a 1 = c a := by
  simp [blockCost]

theorem blockCost_le (h : ∀ i, c i ≤ M) (a n : ℕ) :
    blockCost c a n ≤ n * M := by
  simpa [blockCost] using
    (Finset.sum_le_sum (s := Finset.range n) (fun t _ => h (a + t)))

theorem average_nonneg (h : ∀ i, 0 ≤ c i) (a n : ℕ) : 0 ≤ average c a n :=
  div_nonneg (Finset.sum_nonneg fun t _ => h (a + t)) (Nat.cast_nonneg _)

theorem average_le (h : ∀ i, c i ≤ M) (a : ℕ) {n : ℕ} (hn : 0 < n) :
    average c a n ≤ M := by
  refine (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2 ?_
  rw [mul_comm]
  exact blockCost_le h a n

theorem Legal.cost_nonneg (h : Legal p s) (e : Edge p) (t : ℕ) : 0 ≤ cost s e t :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (h.1 e t).1)

theorem Legal.cost_le (h : Legal p s) (e : Edge p) (t : ℕ) :
    cost s e t ≤ Real.logb 2 (peak p e : ℝ) := by
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast (h.1 e t).1
  · exact_mod_cast (h.1 e t).2

theorem Legal.binary_le (h : Legal p s) (hp : CommonPeak p 2) (e : Edge p) (t : ℕ) :
    cost s e t ≤ 1 := by
  have hlog : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  simpa [hp.2 e, hlog] using h.cost_le e t

theorem averages_bdd (h : ∀ i, c i ≤ M) {n : ℕ} (hn : 0 < n) :
    BddAbove (range fun a => average c a n) := by
  exact ⟨M, by rintro _ ⟨a,rfl⟩; exact average_le h a hn⟩

theorem worst_nonneg (h : ∀ i, 0 ≤ c i) (h' : ∀ i, c i ≤ M) {n : ℕ} (hn : 0 < n) :
    0 ≤ ⨆ a, average c a n :=
  (average_nonneg h 0 n).trans (le_ciSup (averages_bdd h' hn) 0)

theorem longRate_nonneg (h : ∀ i, 0 ≤ c i) (h' : ∀ i, c i ≤ M) :
    0 ≤ longRate c :=
  le_ciInf fun n => worst_nonneg h h' (Nat.succ_pos n)

theorem longRate_le_of_length (h : ∀ i, 0 ≤ c i) (h' : ∀ i, c i ≤ M)
    {n : ℕ} (hn : 0 < n) (hb : ∀ a, average c a n ≤ R) : longRate c ≤ R := by
  obtain _ | n := n
  · exact (lt_irrefl _ hn).elim
  have lo : BddBelow (range fun m : ℕ => ⨆ a, average c a (m+1)) :=
    ⟨0, by rintro _ ⟨k,rfl⟩; exact worst_nonneg h h' (Nat.succ_pos k)⟩
  exact (ciInf_le lo n).trans (ciSup_le hb)

/-- Cutting off whole blocks leaves an error independent of the start and length. -/
theorem repeated_block_le (hM : 0 ≤ M) (h : ∀ i, c i ≤ M) (hR : 0 ≤ R)
    {m : ℕ} (hm : 0 < m) (a₀ : ℕ) (hb : ∀ a ≥ a₀, blockCost c a m ≤ m * R)
    (a n : ℕ) (ha : a₀ ≤ a) : blockCost c a n ≤ n * R + m * M := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hl : n < m
    · have hl' : (n : ℝ) ≤ m := by exact_mod_cast hl.le
      exact (blockCost_le h a n).trans ((mul_le_mul_of_nonneg_right hl' hM).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hR)))
    have he : m + (n-m) = n := by omega
    have hi := ih (n-m) (by omega) (a+m) (by omega)
    calc
      _ = blockCost c a m + blockCost c (a+m) (n-m) := by rw [← blockCost_add, he]
      _ ≤ m * R + ((n-m : ℕ) * R + m * M) := add_le_add (hb a ha) hi
      _ = _ := by rw [← add_assoc, ← add_mul, ← Nat.cast_add, he]

/-- Rates strictly below a threshold give a uniform strict inequality for all long windows. -/
theorem eventually_average_lt (h : ∀ i, 0 ≤ c i) (h' : ∀ i, c i ≤ M)
    (hlt : longRate c < R) : ∀ᶠ n in atTop, ∀ a, average c a n < R := by
  obtain ⟨k,hk⟩ := exists_lt_of_ciInf_lt hlt
  let m := k+1
  have hm : 0 < m := Nat.succ_pos _
  let q := ⨆ a, average c a m
  have hq : q < R := hk
  have hq0 : 0 ≤ q := worst_nonneg h h' hm
  have hblock : ∀ a ≥ 0, blockCost c a m ≤ m * q := by
    intro a _
    have hh : average c a m ≤ q := le_ciSup (averages_bdd h' hm) a
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (m : ℝ))).mp hh
  obtain ⟨N,hN⟩ := exists_nat_gt (m * M / (R-q))
  filter_upwards [eventually_gt_atTop N] with n hn a
  have hd := (div_lt_iff₀ (sub_pos.mpr hq)).mp
    (hN.trans (by exact_mod_cast hn : (N : ℝ) < n))
  have hp : 0 < n := by omega
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).2
  apply lt_of_le_of_lt (repeated_block_le ((h 0).trans (h' 0)) h' hq0 hm 0 hblock a n
    (Nat.zero_le _))
  linarith

theorem longRate_le_of_excess (h : ∀ i, 0 ≤ c i) (h' : ∀ i, c i ≤ M)
    {B : ℝ} (hb : ∀ a n : ℕ, 0 < n → blockCost c a n ≤ n * R + B) :
    longRate c ≤ R := by
  by_contra! hi
  obtain ⟨r,hr,hr'⟩ := exists_between hi
  obtain ⟨N,hN⟩ := exists_nat_gt (B / (r-R))
  have hn : 0 < N+1 := Nat.succ_pos _
  apply hr'.not_ge
  apply longRate_le_of_length h h' hn
  intro a
  apply (div_le_iff₀ (by positivity : 0 < ((N+1 : ℕ) : ℝ))).2
  have hd := (div_lt_iff₀ (sub_pos.mpr hr)).mp hN
  have hh := hb a _ hn
  push_cast at hh ⊢
  linarith

end Attainable
end
