module

public import RateReview.Proofs.Grid.Decision

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Relay
open Effective Score Grid Counter


variable {A : Type}

/-- Each request returns zero on rejection. At a terminal request the
answer is held forever. All other answers become the next memory. -/
structure Mission (A : Type) where
  next : A → ℕ → ℕ
  total : ∀ a, Computable (next a)
  final : A → Bool

inductive Event (A : Type)
  | load
  | start
  | wait
  | mark (a : A)
  deriving Fintype

namespace Mission

variable (M : Mission A)

abbrev Memory (A : Type) := ℕ ⊕ A

def good (a : A) : Memory A → Prop
  | .inl n => M.next a n ≠ 0
  | .inr b => b = a

def act (a : A) : Memory A → Memory A
  | .inl n => if M.final a then .inr a else .inl (M.next a n)
  | .inr b => .inr b

def state (n : ℕ) (f : ℕ → A) : ℕ → Memory A
  | 0 => .inl n
  | i+1 => M.act (f i) (state n f i)

def accepts (n : ℕ) (f : ℕ → A) := ∀ i, M.good (f i) (M.state n f i)
def freezes (n : ℕ) (f : ℕ → A) := ∃ i a, M.state n f i = .inr a

structure Solver where
  code : A → Code
  correct : ∀ a s, Completes (code a) s fun t =>
      Preserves 2 s t ∧ t 2 = M.next a (s 0)

theorem solvable : Nonempty M.Solver := by
  have h (a) := Counter.seek (show 0 < 2 by decide) (M.next a) (M.total a)
  unfold ComputesAt at h
  choose C hC using h
  exact ⟨C,hC⟩

end Mission

open Mission
variable {M : Mission A}

inductive Phase (D : M.Solver)
  | input
  | choose
  | delay (a : A)
  | bump (a : A)
  | work (a : A) (q : (D.code a).Q)
  | test (a : A)
  | count (a : A)
  | emit (a : A)
  | frozen (a : A)
  | dead
  deriving Fintype

namespace Mission.Solver

variable (D : M.Solver)
open Phase

def instruction : Phase D → Option A → Instruction (Phase D)
  | input, none => .write 0 (some 0) true input
  | input, some _ => jump choose
  | choose, none => .stop
  | choose, some a => .write 2 none false (delay a)
  | delay a, _ => .branch (some 2) (some 1) (work a (D.code a).start) (bump a)
  | bump a, _ => .write 2 (some 2) true (delay a)
  | work a q, _ => Counter.attach (work a) (jump (test a)) ((D.code a).inst q)
  | test a, _ => .branch (some 2) none dead (count a)
  | count a, _ => .write 1 (some 1) true (emit a)
  | emit a, _ => .write 0 (some 2) false (if M.final a then frozen a else choose)
  | frozen a, _ => jump (frozen a)
  | dead, _ => .stop

variable [Fintype A]

def engine : Engine (Option A) where
  Q := Phase D
  start := input
  inst := D.instruction

abbrev State := D.engine.State
abbrev Command := D.engine.Command
abbrev law := D.engine.rule

def event (c : D.Command) : Event A :=
  match (c.1 : Phase D),c.2.1 with
  | input, none => .load
  | input, some _ => .start
  | emit a, _ | frozen a, _ => .mark a
  | _, _ => .wait

end Mission.Solver

end Relay

end Attainable
end
