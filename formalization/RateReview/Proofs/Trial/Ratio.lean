module

public import RateReview.Proofs.Trial.Phases
public import RateReview.Proofs.Storage.Attempt
public import RateReview.Proofs.Wire.Channel

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Score Storage Slow


variable {n t : ℕ}

def small (g : ℕ → ℕ) (h : Primrec g) : Value where
  val n := rat (epsF (g n))
  encoded := ⟨_,pr_epsF.comp h,fun _ => rfl⟩
  unit n := by
    rw [epsF_val,abs_of_pos (tolerance_pos _)]
    exact (tol_down (Nat.zero_le _)).trans (by simp [tolerance])

def opposite (v : Value) : Value where
  val n := v.val n * (-1)
  encoded := v.encoded.mul (coded_const _)
  unit n := by simpa using v.unit n

def accuracy := small (fun n => 6*n+6) (by fun_prop)

def slack (n : ℕ) := tolerance (6*n+6)

theorem accurate (n) : ((accuracy.val n : ℚ) : ℝ) = slack n := epsF_val _

theorem slack_pos (n) : 0 < slack n := tolerance_pos _

theorem slack_small (n) : slack n ≤ 1 :=
  (tol_down (Nat.zero_le _)).trans (by simp [tolerance])

abbrev Aux := Fin 4

def origin : Aux → Value :=
  let a := small (fun n => 2*n) (by fun_prop)
  let b := small (fun _ => 0) (by fun_prop)
  ![a,opposite a,b,opposite b]

def sample (n t : ℕ) : Aux → ℝ :=
  ![tolerance (2*n+2*t),-tolerance (2*n+2*t),tolerance (3*t),-tolerance (3*t)]

theorem fresh (n) (i : Aux) : ((origin i).val n : ℝ) = sample n 0 i := by
  fin_cases i <;> simp [origin,opposite,small,sample]

def slowDown (i : Aux) : Storage.Row Aux where
  w j := if j = i then (if i.val < 2 then 1/4 else 1/8) else 0
  pos j := by split_ifs <;> norm_num
  small := by simp; split <;> norm_num

def test : Bool → Storage.Row Aux
  | false => ⟨![1/8,0,0,3/32],by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩
  | true => ⟨![0,1/8,3/32,0],by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

theorem slower (n t) (i : Aux) : (slowDown i).act (sample n t) = sample n (t+1) i := by
  have h₁ := tol_add (2*n+2*t) 2
  have h₂ := tol_add (3*t) 3
  rw [show tolerance 2 = 1/4 by norm_num [tolerance]] at h₁
  rw [show tolerance 3 = 1/8 by norm_num [tolerance]] at h₂
  simp [Storage.Row.act,slowDown,dot,apply_ite Rat.cast,ite_mul]
  rw [sample,sample,show 2*n+2*(t+1)=2*n+2*t+2 by omega,show 3*(t+1)=3*t+3 by omega,h₁,h₂]
  fin_cases i <;> norm_num <;> ring

def resultAt (n t : ℕ) := tolerance (2*n+2*t)/8 - 3*tolerance (3*t)/32

theorem checkF (n t) : (test false).act (sample n t) = resultAt n t := by
  norm_num [Storage.Row.act,dot,test,sample,Fin.sum_univ_succ,resultAt]; ring

theorem checkT (n t) : (test true).act (sample n t) = -resultAt n t := by
  norm_num [Storage.Row.act,dot,test,sample,Fin.sum_univ_succ,resultAt]; ring

theorem negative (h : t < 2*n) : resultAt n t < -slack n := by
  have ht := tol_down (show 3*t+1 ≤ 2*n+2*t by omega)
  rw [tol_half] at ht
  have he := tol_down (show 3*t ≤ 6*n by omega)
  unfold resultAt slack
  rw [tol_add (6*n),show tolerance 6 = 1/64 by norm_num [tolerance]]
  linarith [tolerance_pos (6*n)]

theorem last (n) : slack n < resultAt n (2*n) := by
  unfold resultAt slack
  rw [show 2*n+2*(2*n) = 6*n by omega,show 3*(2*n) = 6*n by omega,tol_add (6*n),
    show tolerance 6 = 1/64 by norm_num [tolerance]]
  linarith [tolerance_pos (6*n)]

end Trial

end Attainable
end
