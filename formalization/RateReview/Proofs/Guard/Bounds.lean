module

public import RateReview.Proofs.Wire.Assembly
public import RateReview.Proofs.Storage.Attempt
public import RateReview.Proofs.Transfer.Burst

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Guard
open Design Effective Signal Storage Wire


structure Rates (B : ℝ) where
  q : Bool → ℚ
  low : ∀ b, (1:ℝ) < 2*q b
  first : 1 < (q false:ℝ) + B
  second : 2 < 2*(q true:ℝ) + B
  noPair : 2*(q false:ℝ) + B < 2
  noTriple : 3*(q true:ℝ) + B < 3

variable {B : ℝ}

theorem exists_rates (hB : 0 < B) (h : B < 1) : Nonempty (Rates B) := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show max (1/2) (1-B) < 1-B/2 from
    max_lt (by linarith) (by linarith))
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show 1-B/2 < 1-B/3 by linarith)
  obtain ⟨ha,ha₀⟩ := max_lt_iff.mp ha
  refine ⟨⟨(fun i => if i then b else a),?_,?_,?_,?_,?_⟩⟩
  · intro i; cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  all_goals simp only [Bool.false_eq_true,ite_false,ite_true]; linarith

theorem gap_le_one {P : ℕ} (h : 2 ≤ P) : gap P ≤ 1 := by
  have hlog : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  simpa [hlog] using Burst.log_gap (show 1 ≤ 1 by decide) (show 1 < 2 by decide) h

abbrev Call (X : Type) := Option X × Bool
def on {X : Type} (a : Call X) (b : Bool) := a.1 = none ∨ a.2 = b
def phase (t : ℕ) := decide (t % 2 = 1)
def demand (b : Bool) (t : ℕ) : ℝ := if t = 0 ∨ phase t = b then 1 else 0

variable (R : Rates B)

theorem Rates.pos (R : Rates B) (b) : 0 ≤ R.q b := by
  apply Rat.cast_nonneg (K := ℝ) |>.mp
  linarith [R.low b]

theorem demand_le (b i) : demand b i ≤ 1 := by unfold demand; split <;> norm_num

theorem demand_two (b i) (hi : 1 ≤ i) :
    blockCost (demand b) i 2 = 1 := by
  rw [show 2 = 1+1 from rfl,blockCost_add,blockCost_one,blockCost_one]
  have h : phase (i+1) = !phase i := by
    unfold phase
    apply Bool.eq_iff_iff.mpr
    simp; omega
  simp only [demand,h,show i ≠ 0 by omega,Nat.succ_ne_zero,false_or]
  cases b <;> cases phase i <;> norm_num

include R in
theorem demand_cost (b : Bool) (a n : ℕ) (hn : 0 < n) :
    blockCost (demand b) a n ≤ n * (R.q b : ℝ) + B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|_|_|k
    · contradiction
    · rw [blockCost_one,Nat.cast_one]
      apply (demand_le ..).trans
      cases b
      · linarith [R.first]
      · linarith [R.second,R.noTriple]
    · change blockCost _ a 2 ≤ (↑(2:ℕ) : ℝ) * _ + _
      norm_num
      cases b
      · have he : blockCost (demand false) a 2 = 1 := by
          cases a with
          | zero =>
            rw [show 2 = 1+1 from rfl,blockCost_add,blockCost_one,blockCost_one]
            norm_num [demand,phase]
          | succ k => exact demand_two _ _ (by omega)
        rw [he]
        linarith [R.first,R.low false]
      · have hf := blockCost_le (demand_le true) a 2
        norm_num at hf
        linarith [R.second]
    · rw [show k+1+1+1 = k+1+2 from rfl,blockCost_add,demand_two b (a+(k+1)) (by omega)]
      have h := ih (k+1) (by omega) (by omega)
      push_cast at h ⊢
      linarith [R.low b]

include R in
theorem single {X : Type} {a : ℕ → Call X} {c : Bool → ℕ → ℝ}
    (hc : ∀ i b, on (a i) b → 1 ≤ c b i)
    (hcost : ∀ b i n, 0 < n → blockCost (c b) i n ≤ n * (R.q b : ℝ) + B) :
    ∀ i, (a (i+1)).1 ≠ none := by
  have hd (i) : ¬(on (a i) false ∧ on (a (i+1)) false) := by
    rintro ⟨h,h'⟩
    have h₂ := hcost false i (1+1) (by decide)
    rw [blockCost_add,blockCost_one,blockCost_one] at h₂
    push_cast at h₂
    linarith [hc _ _ h,hc _ _ h',R.noPair]
  intro i h
  have hm (k) (hh : ¬on (a k) false) : on (a k) true :=
    Or.inr (Bool.eq_true_of_not_eq_false (fun h => hh (.inr h)))
  have h₀ := hm i (fun h' => hd i ⟨h',.inl h⟩)
  have h₁ : on (a (i+1)) true := .inl h
  have h₂ := hm (i+1+1) (fun h' => hd _ ⟨.inl h,h'⟩)
  have hh := hcost true i (1+1+1) (by decide)
  rw [blockCost_add,blockCost_add,blockCost_one,blockCost_one,blockCost_one] at hh
  push_cast at hh
  linarith [hc _ _ h₀,hc _ _ h₁,hc _ _ h₂,R.noTriple]

end Guard

end Attainable
end
