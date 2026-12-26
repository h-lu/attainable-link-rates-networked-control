module

public import RateReview.Proofs.Dial.Pin

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


variable {q : Fraction}

def count (q : Fraction) (i : ℕ) := i*q.1.toNat / den q

def beat (q : Fraction) (i : ℕ) := decide (count q i < count q (i+1))

def bit (b : Bool) : ℝ := if b then 1 else 0

@[fun_prop] theorem pr_count : Primrec (fun z : Fraction × ℕ => count z.1 z.2) := by
  unfold count den
  fun_prop

@[fun_prop] theorem pr_beat : Primrec (fun z : Fraction × ℕ => beat z.1 z.2) := by
  unfold beat
  fun_prop

theorem count_add (q : Fraction) (i : ℕ) :
    count q (i+den q) = count q i + q.1.toNat := by
  unfold count
  rw [add_mul,Nat.add_mul_div_left _ _ (by unfold den; omega)]

theorem periodic (q : Fraction) : Function.Periodic (beat q) (den q) := by
  intro i
  rw [beat,beat,add_right_comm i (den q) 1,count_add,count_add]
  simp

theorem mod_period {A : Type} {f : ℕ → A} {m : ℕ} (h : Function.Periodic f m) (i) :
    f (i%m) = f i := by
  have hh := h.nat_mul (i/m) (i%m)
  rw [Nat.cast_id,mul_comm,Nat.mod_add_div] at hh
  exact hh.symm

theorem rounded (h : 0 ≤ rat q) (i : ℕ) : (count q i:ℝ) ≤ i*(rat q:ℝ) ∧
    i*(rat q:ℝ) < (count q i:ℝ)+1 := by
  have hd : 0 < den q := Nat.succ_pos _
  have hn : 0 ≤ q.1 := by
    rw [rat_den] at h
    rw [le_div_iff₀ (by positivity),zero_mul] at h
    exact_mod_cast h
  have he : (rat q:ℝ) = (q.1.toNat:ℝ) / den q := by
    rw [rat_den,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    exact congrArg (fun a : ℝ => a / den q) (by exact_mod_cast (Int.toNat_of_nonneg hn).symm)
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  unfold count
  constructor
  · exact_mod_cast Nat.div_mul_le_self (i*q.1.toNat) (den q)
  · rw [add_mul,one_mul]; exact_mod_cast Nat.lt_div_mul_add hd

theorem change (h : 0 ≤ rat q) (h' : rat q ≤ 1) (i) :
    bit (beat q i) = (count q (i+1):ℝ) - count q i := by
  have hi := rounded h i
  have hj := rounded h (i+1)
  have hx : 0 ≤ (rat q:ℝ) ∧ (rat q:ℝ) ≤ 1 := by exact_mod_cast And.intro h h'
  push_cast at hj
  have hlo : count q i ≤ count q (i+1) := by
    by_contra! he
    have ha : (count q (i+1) : ℝ)+1 ≤ count q i := by exact_mod_cast he
    linarith
  have hhi : count q (i+1) < count q i + 2 := by
    have ha : (count q (i+1) : ℝ) < (count q i:ℝ)+2 := by linarith
    exact_mod_cast ha
  by_cases he : count q (i+1) = count q i
  · simp [beat,bit,he]
  · simp [beat,bit,show count q (i+1) = count q i + 1 by omega]

theorem rounded_sum (h : 0 ≤ rat q) (h' : rat q ≤ 1) (a n) :
    blockCost (bit ∘ beat q) a n = (count q (a+n) : ℝ) - count q a := by
  induction n with
  | zero => simp [blockCost]
  | succ n ih =>
    rw [blockCost_add,blockCost_one,Function.comp_apply,change h h',ih,← Nat.add_assoc]
    ring

end Dial

end Attainable
end
