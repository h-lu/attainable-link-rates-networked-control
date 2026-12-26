module

public import RateReview.Proofs.Ternary.Fourth

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

open Storage Score

abbrev Flag := Option Bool
abbrev Stamp := Bool × Flag
abbrev Symbol := Option Stamp
abbrev Trace := ℕ → Symbol

def birth : Flag := some false
def rest : Flag := none
def finish : Flag := some true

def unit (n : ℕ) := (1/4:ℝ)^n

theorem unit_pos (n) : 0 < unit n := by unfold unit; positivity
theorem unit_le (n) : unit n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem spacing (h : i < j) : 4*unit j ≤ unit i := by
  have hh : unit j ≤ unit (i+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [unit,unit,pow_succ] at hh
  unfold unit; linarith

def baseValue : Value where
  val n := rat (epsF (2*n))
  encoded := ⟨fun n => epsF (2*n),by fun_prop,fun _ => rfl⟩
  unit n := by
    rw [epsF_val,abs_of_nonneg (tolerance_pos _).le]
    simpa [tolerance] using Slow.tol_down (Nat.zero_le (2*n))

theorem value (n) : ((baseValue.val n):ℝ) = unit n := by
  simp only [baseValue,epsF_val,unit,tolerance,pow_mul,one_div,inv_pow]
  norm_num

def seed (d i : Bool) : Value where
  val n := (if i then (if d then 1/2 else -1) else (if d then -1 else 1/2)) *
    (if i then baseValue.val n else 1)
  encoded := by
    apply CodedRat.mul (coded_const _)
    cases i
    · exact coded_const _
    exact baseValue.encoded
  unit n := by
    cases i <;> cases d <;> norm_num [value,abs_mul,abs_of_pos (unit_pos _)] <;>
      linarith [unit_le n]

def scale (i : Bool) : Storage.Row Bool where
  w j := if j = i then (if i then 1/4 else 1/16) else 0
  pos := by intro j; split_ifs <;> norm_num
  small := by cases i <;> norm_num [Fintype.sum_bool]

def sum : Storage.Row Bool where
  w _ := 1/8
  pos := by norm_num
  small := by norm_num [Fintype.sum_bool]

def column (d : Bool) (n m : ℕ) (i : Bool) : ℝ :=
  ((seed d i).val n:ℝ) * (if i then unit m else (unit m)^2)

theorem start (d n i) : column d n 0 i = ((seed d i).val n:ℝ) := by simp [column,unit]

theorem update (d n m i) : (scale i).act (column d n m) = column d n (m+1) i := by
  cases i <;> norm_num [Storage.Row.act,scale,column,dot,unit,pow_succ,Fintype.sum_bool] <;> ring

theorem read (d : Bool) (n m) : sum.act (column d n m) =
    if d then unit m*(unit n/2-unit m)/8 else unit m*(unit m/2-unit n)/8 := by
  cases d <;> norm_num [Storage.Row.act,sum,column,dot,seed,value,Fintype.sum_bool] <;> ring

theorem identifies (hh : ∀ d, sum.act (column d n m) < 0) : m=n := by
  have hp := hh true
  have hq := hh false
  simp only [read,ite_true,Bool.false_eq_true,ite_false] at hp hq
  rcases lt_trichotomy m n with h|h|h
  · nlinarith [unit_pos m,unit_pos n,spacing h]
  · exact h
  nlinarith [unit_pos m,unit_pos n,spacing h]

theorem correct (d n) : sum.act (column d n n) = -(unit n)^2/16 := by
  rw [read]; split <;> ring

end Token

end Attainable
end
