module

public import RateReview.Proofs.Index.Tests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

def tick (z : ℕ × ℕ) : ℕ × ℕ :=
  if z.2%3=2 then (z.1+1,z.2/3) else z

def digit (t : ℕ) := tick^[t+1] (0,t)

@[fun_prop] theorem pr_digit : Primrec digit := by
  have ht : Primrec tick := by unfold tick; fun_prop
  unfold digit; fun_prop

theorem constant (i t : ℕ) (h : t%3 ≠ 2) (n) : tick^[n] (i,t) = (i,t) := by
  exact Function.iterate_fixed (f := tick) (by simp [tick,h]) n

theorem ends (i t : ℕ) (hn : t < n) : tick^[n] (i,t) = tick^[t+1] (i,t) := by
  induction t using Nat.strong_induction_on generalizing i n with
  | ind t ih =>
    by_cases h : t%3=2
    · cases n with
      | zero => contradiction
      | succ n =>
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,tick,ite_eq_left h]
        exact (ih (t/3) (by omega) (i+1) (by omega)).trans
          (ih (t/3) (by omega) (i+1) (by omega)).symm
    rw [constant _ _ h,constant _ _ h]

theorem more (t : ℕ) : digit (3*t+2) = ((digit t).1+1,(digit t).2) := by
  let s := fun p : ℕ × ℕ => (p.1+1,p.2)
  have hs : Function.Commute tick s := fun z => by
    unfold s tick; dsimp only; split <;> rfl
  rw [digit,Function.iterate_succ_apply,
    show tick (0,3*t+2) = (1,t) by simp [tick]; omega,ends _ _ (by omega : t < 3*t+2)]
  exact hs.iterate_left (t+1) (0,t)

def pulse (m t : ℕ) := decide (t % (2*(m+1)) < m+1)

def word (x : ℕ → ℕ) (t : ℕ) :=
  pulse (x (digit t).1) ((digit t).2 / 3)

def tail (x : ℕ → ℕ) (i) := x (i+1)

@[fun_prop] theorem pr_pulse : Primrec (fun z : ℕ × ℕ => pulse z.1 z.2) := by
  unfold pulse; fun_prop

theorem c_word {Z : Type} [Primcodable Z] {v : Z → ℕ → ℕ}
    (hc : Computable (fun p : Z × ℕ => v p.1 p.2)) :
    Computable (fun p : Z × ℕ => word (v p.1) p.2) := by
  have hs : Primrec (fun p : Z × ℕ => (p.1,(digit p.2).1)) := by fun_prop
  have hu : Primrec (fun p : Z × ℕ => (digit p.2).2 / 3) := by fun_prop
  exact (pr_pulse.to_comp.comp ((hc.comp hs.to_comp).pair hu.to_comp)).of_eq fun _ => rfl

@[simp] theorem first (x t) : word x (3*t) = pulse (x 0) t := by
  rw [word,digit,constant _ _ (by omega : (3*t)%3 ≠ 2)]
  simp

@[simp] theorem second (x t) : word x (3*t+1) = pulse (x 0) t := by
  rw [word,digit,constant _ _ (by omega : (3*t+1)%3 ≠ 2)]
  dsimp; rw [show (3*t+1)/3=t by omega]

@[simp] theorem third (x t) : word x (3*t+2) = word (tail x) t := by
  rw [word,more,word]; rfl

end Ternary

end Attainable
end
