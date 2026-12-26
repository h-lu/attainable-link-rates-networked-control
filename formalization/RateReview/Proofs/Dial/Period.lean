module

public import RateReview.Proofs.Dial.Rounding

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


abbrev Signal := Bool × Bool
def digit (s : Signal) (b : Bool) := if b then s.2 else s.1

def peak (P : ℕ) (b : Bool) := if b then P else P-1
def toll (P : ℕ) (b : Bool) := top (peak P b)

theorem toll_eq (P b) : toll P b = bottom P + gap P * bit b := by
  cases b <;> simp [toll,peak,bit,gap_eq,bottom]

namespace Prices
variable {P : ℕ} (R : Prices P)

def period (j) := den (R.quota j false) * den (R.quota j true)
def letter (j i : ℕ) : Signal := (beat (R.quota j false) i,beat (R.quota j true) i)
def loop (j) := initial (R.letter j) (R.period j)

theorem pos_period (j) : 0 < R.period j := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem regular_loop : Computable R.loop := by
  let u (q : Quote) := initial (fun i => (beat q.2.1 i,beat q.2.2 i)) (den q.2.1 * den q.2.2)
  have h : Primrec u := by unfold u initial den; fun_prop
  exact h.to_comp.comp R.c_q

theorem scheduled (j i) :
    Reel.front (Reel.cycle (R.loop j)) i = some (R.letter j i) := by
  have ha : Function.Periodic (R.letter j) (R.period j) := by
    intro t
    have hx := (periodic (R.quota j false)).nat_mul (den (R.quota j true)) t
    have hy := (periodic (R.quota j true)).nat_mul (den (R.quota j false)) t
    rw [Nat.cast_id,mul_comm] at hx
    rw [Nat.cast_id] at hy
    exact Prod.ext hx hy
  rw [Reel.lap,loop,length_initial]
  simp [initial,Nat.mod_lt i (R.pos_period j),mod_period ha]

def batch (j b i) := toll P (digit (R.letter j i) b)

theorem batch_eq (j b a n) : blockCost (R.batch j b) a n =
    n * bottom P + gap P * ((count (R.quota j b) (a+n) : ℝ) - count (R.quota j b) a) := by
  obtain ⟨h₁,h₂⟩ := R.proper j b
  have he (i) : R.batch j b i = bottom P + gap P * (bit ∘ beat (R.quota j b)) i := by
    rw [batch,toll_eq]; cases b <;> rfl
  rw [← rounded_sum h₁.le h₂.le]
  simp only [blockCost,he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.mul_sum]

theorem upper_batch (j b a n) :
    blockCost (R.batch j b) a n ≤ n * R.budget j b + gap P := by
  have hx := (R.proper j b).1.le
  have hi := (rounded hx (a+n)).1
  have hj := (rounded hx a).2
  push_cast at hi
  have he := mul_le_mul_of_nonneg_left (R.below j b).le (Nat.cast_nonneg (α := ℝ) n)
  rw [batch_eq]
  unfold level at he
  linarith [mul_le_mul_of_nonneg_left hi (separation R.high).le,
    mul_lt_mul_of_pos_left hj (separation R.high)]

theorem prefix_batch (j b n) :
    blockCost (R.batch j b) 0 n ≤ n * R.budget j b := by
  have hi := (rounded (R.proper j b).1.le n).1
  have he := mul_le_mul_of_nonneg_left (R.below j b).le (Nat.cast_nonneg (α := ℝ) n)
  rw [batch_eq,zero_add,show count _ 0 = 0 by simp [count],Nat.cast_zero]
  unfold level at he
  linarith [mul_le_mul_of_nonneg_left hi (separation R.high).le]

theorem lower_batch (j b n) :
    n * level P (R.quota j b) - gap P ≤ blockCost (R.batch j b) 0 n := by
  have hi := (rounded (R.proper j b).1.le n).2
  rw [batch_eq,zero_add,show count _ 0 = 0 by simp [count],Nat.cast_zero]
  unfold level
  linarith [mul_lt_mul_of_pos_left hi (separation R.high)]

end Prices

end Dial

end Attainable
end
