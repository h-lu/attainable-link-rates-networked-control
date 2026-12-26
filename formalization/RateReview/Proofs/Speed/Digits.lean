module

public import RateReview.Proofs.Speed.Output

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


def word (i : ℕ) := (Nat.digits 2 i).map fun j => decide (j=1)

theorem def_word (q : ℚ) :
    rationalWord q = rational (decide (q.num < 0)) (word q.num.natAbs) (word q.den) := by
  simp [rationalWord,rational,bits,binaryWord,word,Function.comp_def]

theorem null_iff {i} : word i = [] ↔ i = 0 := by simp [word,Nat.digits_eq_nil_iff_eq_zero]

theorem le_twice {i} (hi : i ≠ 0) : 2^(word i).length ≤ 2*i := by
  simp only [word,List.length_map]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : i/2 = 0
    · have : i = 1 := by omega
      rw [this,Nat.digits_def' (by decide) (by decide)]
      norm_num
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hi),List.length_cons,pow_succ]
    have := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hi) (by decide : 1 < 2)) he
    omega

theorem upper (i) : i < 2^(word i).length := by
  simpa [word] using (Nat.lt_base_pow_length_digits (m := i) (by decide : 1 < 2))

theorem abs_fraction (q : ℚ) : |(q:ℝ)| = (q.num.natAbs : ℝ)/q.den := by
  rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den)]
  congr 1
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

def yes (q : ℚ) (m : ℕ) :=
  word q.num.natAbs ≠ [] ∧ (word q.den).length < m+(word q.num.natAbs).length

theorem detects {q m} (h : yes q m) : tolerance m < |(q:ℝ)| := by
  rw [abs_fraction,tolerance,div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr q.den_pos),one_mul]
  have hm := le_twice (mt null_iff.mpr h.1)
  have ht := (upper q.den).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (word q.den).length ≤ m+(word q.num.natAbs).length-1 by have := h.2; omega))
  have hc := Nat.mul_lt_mul_of_pos_right ht (by decide : 0 < 2)
  rw [← pow_succ,Nat.sub_add_cancel (by have := h.2; omega),pow_add] at hc
  have hh := hc.trans_le (Nat.mul_le_mul_left _ hm)
  rw [mul_comm (q.num.natAbs:ℝ)]
  exact_mod_cast (show q.den < 2^m * q.num.natAbs by nlinarith)

theorem enough {q : ℚ} {m} (h : 2*tolerance m < |(q:ℝ)|) : yes q m := by
  rw [abs_fraction,tolerance,← mul_div_assoc,mul_one,
    div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr q.den_pos)] at h
  have hh : 2*q.den < q.num.natAbs * 2^m := by exact_mod_cast h
  refine ⟨fun he => ?_,?_⟩
  · rw [null_iff.mp he,zero_mul] at hh; omega
  by_contra! he
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_add,mul_comm] at ha
  exact (hh.trans ((Nat.mul_lt_mul_of_pos_right (upper _) (Nat.two_pow_pos _)).trans_le
    (ha.trans (le_twice q.den_pos.ne')))).false

end Speed

end Attainable
end
