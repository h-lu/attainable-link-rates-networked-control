module

public import RateReview.Proofs.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite version of the missing-arc argument of §11.1. Close prefix excesses
force equal letters in both directions. Thus a tight interval is a segment of a
periodic word whose period is bounded solely in terms of B and the cost gap. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Burst

/-- Different letter costs differ by at least g. -/
def Separated (g : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ i j, w i < w j → g ≤ w j - w i

theorem log_gap {P a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ P) :
    gap P ≤ Real.logb 2 b - Real.logb 2 a := by
  have hp : 1 < P := by omega
  have hp' : 0 < P-1 := by omega
  have ha' : 0 < a := ha
  have hb' : 0 < b := by omega
  unfold gap
  rw [← Real.logb_div (by positivity) (by positivity),
      ← Real.logb_div (by positivity) (by positivity)]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hbound : P * a ≤ b * (P-1) := by
    have h1 := Nat.mul_le_mul_left P (show a+1 ≤ b by omega)
    rw [Nat.mul_add,mul_one] at h1
    rw [Nat.mul_sub,mul_one,Nat.mul_comm b P]
    omega
  exact_mod_cast hbound

theorem cost_separated {p : Plant} {s : Protocol p} {P : ℕ} (hp : CommonPeak p P)
    (hl : Legal p s) (e : Edge p) : Separated (gap P) (cost s e) := by
  intro i j h
  have hlt : s.clock e i < s.clock e j := by
    by_contra! hle
    exact h.not_ge (Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (hl.1 e j).1) (by exact_mod_cast hle))
  exact log_gap (hl.1 e i).1 hlt ((hl.1 e j).2.trans_eq (hp.2 e))

variable {w : ℕ → ℝ} {B g R : ℝ} {n i j : ℕ}

/-- Prefix excess of a word at candidate rate R. -/
def debt (w : ℕ → ℝ) (R : ℝ) (t : ℕ) := blockCost w 0 t - t * R

@[simp] theorem debt_zero (w : ℕ → ℝ) (R : ℝ) : debt w R 0 = 0 := by simp [debt]

theorem debt_succ (w : ℕ → ℝ) (R : ℝ) (i : ℕ) :
    debt w R (i+1) = debt w R i + w i - R := by
  unfold debt
  rw [blockCost_add,blockCost_one,zero_add,Nat.cast_add,Nat.cast_one]
  ring

/-- Number of half-open cells covering the prefix excess interval. -/
def cells (B g : ℝ) : ℕ := ⌊B / (g - B)⌋₊ + 1

theorem close_pair (h : B < g) (x : ℕ → ℝ)
    (hx : ∀ i ≤ cells B g, x i ∈ Icc 0 B) :
    ∃ i j, i < j ∧ j ≤ cells B g ∧ |x j - x i| < g - B := by
  have hd := sub_pos.mpr h
  let f : Fin (cells B g + 1) → Fin (cells B g) := fun k =>
    ⟨⌊x k / (g-B)⌋₊,Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hx k (Nat.le_of_lt_succ k.isLt)).2 hd.le))⟩
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hp : ∃ i j : Fin (cells B g + 1), i < j ∧ f i = f j := by
    rcases hne.lt_or_gt with ht | ht
    · exact ⟨a,b,ht,he⟩
    · exact ⟨b,a,ht,he.symm⟩
  obtain ⟨i,j,hij,hf⟩ := hp
  refine ⟨i,j,hij,Nat.le_of_lt_succ j.isLt,?_⟩
  have hlu (k : Fin (cells B g + 1)) :
      ((f k).val : ℝ) ≤ x k / (g-B) ∧ x k / (g-B) < (f k).val + (1 : ℝ) :=
    ⟨Nat.floor_le (div_nonneg (hx k (Nat.le_of_lt_succ k.isLt)).1 hd.le),
      Nat.lt_floor_add_one _⟩
  have ha := hlu i
  have hb := hlu j
  rw [hf] at ha
  rw [abs_lt]
  constructor
  · have hl := (div_lt_one hd).mp (show (x i - x j) / (g-B) < 1 by rw [sub_div]; linarith)
    linarith
  · exact (div_lt_one hd).mp (by rw [sub_div]; linarith)

theorem step_rigid (hs : Separated g w)
    (h₀ : |debt w R j - debt w R i| ≤ B)
    (h₁ : |debt w R (j+1) - debt w R (i+1)| ≤ B)
    (hclose : |debt w R j - debt w R i| < g-B ∨
      |debt w R (j+1) - debt w R (i+1)| < g-B) :
    w i = w j := by
  rw [abs_le] at h₀ h₁
  simp only [abs_lt] at hclose
  have hs₁ := debt_succ w R i
  have hs₂ := debt_succ w R j
  rcases lt_trichotomy (w i) (w j) with h | h | h
  · rcases hclose with h' | h' <;> linarith [hs i j h]
  · exact h
  · rcases hclose with h' | h' <;> linarith [hs j i h]

theorem debt_dist (hb : ∀ k ≤ n, debt w R k ∈ Icc 0 B) (hi : i ≤ n) (hj : j ≤ n) :
    |debt w R j - debt w R i| ≤ B := by
  obtain ⟨hi₀,hi₁⟩ := hb _ hi
  obtain ⟨hj₀,hj₁⟩ := hb _ hj
  rw [abs_le]
  constructor <;> linarith

theorem step_delta (he : w i = w j) :
    debt w R (j+1) - debt w R (i+1) = debt w R j - debt w R i := by
  rw [debt_succ,debt_succ,he]
  ring

theorem close_back (hs : Separated g w) (hb : ∀ k ≤ n, debt w R k ∈ Icc 0 B)
    (hij : i ≤ j) (hj : j ≤ n) (h : |debt w R j - debt w R i| < g-B) :
    |debt w R (j-i) - debt w R 0| < g-B := by
  induction i generalizing j with
  | zero => simpa using h
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have he := step_rigid hs (debt_dist hb (by omega : i ≤ n) (by omega : j ≤ n))
        (debt_dist hb (hij.trans hj) hj) (Or.inr h)
      rw [step_delta he] at h
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (by omega : i ≤ j) (by omega) h

theorem close_forward (hs : Separated g w) (hb : ∀ k ≤ n, debt w R k ∈ Icc 0 B)
    {m : ℕ} (h : |debt w R m - debt w R 0| < g-B)
    (i : ℕ) (hi : m+i ≤ n) : |debt w R (m+i) - debt w R i| < g-B := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hlo := ih (by omega)
    have he := step_rigid hs (debt_dist hb (by omega : i ≤ n) (by omega : m+i ≤ n))
      (debt_dist hb (by omega) hi) (Or.inl hlo)
    rwa [Nat.add_succ,step_delta he]

theorem short_period (hs : Separated g w) (h : B < g) (hn : 0 < n)
    (hb : ∀ k ≤ n, debt w R k ∈ Icc 0 B) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ m ≤ cells B g ∧ ∀ i, m+i < n → w (m+i) = w i := by
  by_cases hl : n ≤ cells B g
  · exact ⟨n,hn,le_rfl,hl,fun i hi => by omega⟩
  obtain ⟨i,j,hij,hj,hc⟩ := close_pair h (debt w R) fun k hk => hb _ (by omega)
  have h0 := close_back hs hb hij.le (by omega) hc
  refine ⟨j-i,by omega,by omega,by omega,?_⟩
  intro t ht
  have he := close_forward hs hb h0 t ht.le
  exact (step_rigid hs (debt_dist hb (by omega) ht.le)
    (debt_dist hb (by omega) ht) (Or.inl he)).symm

end Burst

end Attainable
end
