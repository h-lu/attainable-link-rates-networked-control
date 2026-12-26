module

public import RateReview.Proofs.OrdinaryD

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


/-- State indices are bounded by d inclusively. The transition table is indexed
by a pair of a state and an encoded symbol. Out-of-range lookups return zero. -/
abbrev Machine := ℕ × List ℕ × List ℕ

def emptyMachine : Machine := (0,[],[])

def seed (d : ℕ) (c : Machine) := min d c.1

def transition (d : ℕ) (z : Machine × ℕ × ℕ) :=
  min d (z.1.2.1.getD (Nat.pair z.2.1 z.2.2) 0)

def readout (c : Machine) (q : ℕ) := c.2.2.getD q 0

def walk (d : ℕ) (z : Machine × List ℕ) :=
  z.2.foldl (fun q a => transition d (z.1,q,a)) (seed d z.1)

def tick (d : ℕ) (z : Machine × ℕ) :=
  (fun q => transition d (z.1,q,0))^[z.2] (seed d z.1)

def drive (d : ℕ) (z : Machine × List ℕ) := readout z.1 (walk d z)
def emit (d : ℕ) (z : Machine × ℕ) := readout z.1 (tick d z)

@[fun_prop] theorem pr_seed : Primrec (fun t : ℕ × Machine => seed t.1 t.2) := by
  unfold seed
  fun_prop

@[fun_prop] theorem pr_transition : Primrec (fun t : ℕ × Machine × ℕ × ℕ => transition t.1 t.2) := by
  unfold transition
  fun_prop

@[fun_prop] theorem pr_readout : Primrec (fun t : Machine × ℕ => readout t.1 t.2) := by
  unfold readout
  fun_prop

@[fun_prop] theorem pr_walk : Primrec (fun t : ℕ × Machine × List ℕ => walk t.1 t.2) := by
  unfold walk
  fun_prop

@[fun_prop] theorem pr_tick : Primrec (fun t : ℕ × Machine × ℕ => tick t.1 t.2) := by
  unfold tick
  fun_prop

@[fun_prop] theorem pr_drive : Primrec (fun t : ℕ × Machine × List ℕ => drive t.1 t.2) := by
  unfold drive
  fun_prop

@[fun_prop] theorem pr_emit : Primrec (fun t : ℕ × Machine × ℕ => emit t.1 t.2) := by
  unfold emit
  fun_prop


variable (d : ℕ) (c : Machine)

@[simp] theorem walk_nil : walk d (c,[]) = seed d c := rfl

@[simp] theorem walk_snoc (l : List ℕ) (a : ℕ) :
    walk d (c,l ++ [a]) = transition d (c,walk d (c,l),a) := by
  simp only [walk,List.foldl_append,List.foldl_cons,List.foldl_nil]

@[simp] theorem tick_zero : tick d (c,0) = seed d c := rfl
@[simp] theorem tick_succ (t : ℕ) : tick d (c,t+1) = transition d (c,tick d (c,t),0) :=
  Function.iterate_succ_apply' _ _ _

theorem walk_le (l : List ℕ) : walk d (c,l) ≤ d := by
  induction l using List.reverseRecOn with
  | nil => exact min_le_left _ _
  | append_singleton => rw [walk_snoc]; exact min_le_left _ _

theorem tick_le (t : ℕ) : tick d (c,t) ≤ d := by
  cases t with
  | zero => exact min_le_left _ _
  | succ => rw [tick_succ]; exact min_le_left _ _

theorem tick_constant {i j : ℕ} (h : tick d (c,i) = tick d (c,j)) (k : ℕ) :
    tick d (c,i+k) = tick d (c,j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc,tick_succ,tick_succ,ih]

theorem tick_walk (t : ℕ) : tick d (c,t) = walk d (c,List.replicate t 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tick_succ,ih,List.replicate_succ',walk_snoc]

theorem clock_rep {Q : Type} [Finite Q] {f : ℕ → ℕ}
    (q : Q) (step : Q → Q) (out : Q → ℕ) (h : ∀ t, f t = out (step^[t] q)) :
    ClockMachine f := by
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨_,e q,fun i => e (step (e.symm i)),fun i => out (e.symm i),fun t => ?_⟩
  rw [h]
  apply congrArg out
  induction t with
  | zero => exact (e.symm_apply_apply _).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [Equiv.symm_apply_apply]
    exact congrArg step ih

theorem device_rep {α Q : Type} [Finite Q] {u : α → α} {f : List α → ℕ}
    (q : Q) (step : Q → α → Q) (out : Q → ℕ)
    (h : ∀ l, f l = out ((l.map u).foldl step q)) : Device u f := by
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨_,e q,fun i a => e (step (e.symm i) a),fun i => out (e.symm i),fun l => ?_⟩
  rw [h]
  apply congrArg out
  induction l using List.reverseRecOn with
  | nil => exact (e.symm_apply_apply _).symm
  | append_singleton l a ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil,Equiv.symm_apply_apply,← ih]

end Automata

end Attainable
end
