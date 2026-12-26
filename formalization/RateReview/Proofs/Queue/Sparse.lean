module

public import RateReview.Proofs.Queue.Representation

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

variable {p : ℕ → ℕ} {e : ℕ → Event Symbol}

variable {M : Mission Symbol} (D : M.Solver)

open Rhythm

def penalty (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0

def Sparse (P : ℕ → Prop) := ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, ∀ n : ℕ,
  blockCost (penalty P) 0 n ≤ n*ε+b

theorem intervals {P} (h : Sparse P) (N) : ∃ a, ∀ j < N, ¬ P (a+j) := by
  by_contra! hh
  let c : ℕ → ℝ := fun i => if P i then 1 else 0
  have h₁ (a) : 1 ≤ blockCost c a N := by
    obtain ⟨j,hj,hp⟩ := hh a
    have he : c (a+j) = 1 := ite_eq_left hp
    rw [← he]
    exact Finset.single_le_sum (f := fun i => c (a+i))
      (fun _ _ => by unfold c; split <;> norm_num) (Finset.mem_range.mpr hj)
  have h₂ (m : ℕ) : (m:ℝ) ≤ blockCost c 0 (m*N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,blockCost_add,Nat.cast_succ]
      exact add_le_add ih (h₁ _)
  let ε := 1/(N+1:ℝ)
  have he : (N:ℝ)*ε < 1 := by
    rw [show ε = _ from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨b,hb⟩ := h ε (by unfold ε; positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (b/(1-N*ε))
  rw [div_lt_iff₀ (by linarith : 0 < 1-N*ε)] at hm
  have hi := (h₂ m).trans (hb _)
  rw [Nat.cast_mul] at hi
  linarith

variable {B : Amount}

theorem spare (hc : Cap (bill w) half B) : Sparse (fun i => w i = none) := by
  intro ε hε
  obtain ⟨k,hk⟩ := Ledger.tolerance_small hε
  refine ⟨2*B k,fun n => ?_⟩
  have he (t) : penalty (fun i => w i = none) t + 1 =
      charge (bill w) 0 t + charge (bill w) 1 t := by
    rcases h : w t with _|⟨(_|_),x⟩ <;>
      norm_num [penalty,charge,bill,h,showAt,Rhythm.cost,Dial.bit,flag]
  have hh : blockCost (penalty (fun i => w i = none)) 0 n + n =
      blockCost (charge (bill w) 0) 0 n + blockCost (charge (bill w) 1) 0 n := by
    have hi := Finset.sum_congr (s₂ := Finset.range n) rfl (fun i _ => he (0+i))
    simpa only [blockCost,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one] using hi
  have h₀ := hc k 0 0 n
  have h₁ := hc k 1 0 n
  unfold half at h₀ h₁
  linarith [mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (α := ℝ) n)]

end Queue

end Attainable
end
