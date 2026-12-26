module

public import RateReview.Proofs.Queue.Machine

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

def game (ht : PrimrecPred T) : Script.Game Symbol (List Symbol) where
  start _ := []
  allow a l := test T (l++[a])
  act a l := l++[a]
  stop _ := false
  init := .const _
  test a := preimage (pr_test ht).computablePred (by fun_prop)
  step _ := by fun_prop
  final := by simp

theorem path (ht : PrimrecPred T) : (game ht).mission.accepts 0 w ↔ good T w := by
  have hs (i : ℕ) : (game ht).state 0 w i = initial w i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Script.Game.state,ih,initial_succ]; rfl
  rw [show 0 = 2*(0:ℕ) by rfl,Script.Game.path_iff,checked]
  simp only [Script.Game.Path,hs]
  constructor
  · intro h t
    cases t with
    | zero => simp [test,initial]
    | succ t => rw [initial_succ]; exact h t
  intro h t
  have hh := h (t+1)
  rw [initial_succ] at hh; exact hh

structure Represents {S A : Type} {E : Screen S} (T : ℕ × List ℕ → Prop)
    (R : Law S A E) (out : A → Symbol) : Prop where
  valid : ∀ u, R.Plays u → good T (out ∘ u)
  produce : ∀ w, good T w → ∃ V : ℕ → ℕ → A, (∀ j, R.Plays (V j)) ∧
    (∀ j i, out (V j i) = w (j+i)) ∧ (Computable w → Regular fun z : ℕ × ℕ => V z.1 z.2)

theorem represents (ht : PrimrecPred T) (D : (game ht).mission.Solver) :
    Represents T (law D) Prod.fst := by
  refine ⟨fun _ h => (path ht).mp (accepts D h),fun w hw => ?_⟩
  let f (y : ℕ) : Trace := fun i => w (y+i)
  have h (y) : (game ht).mission.accepts 0 (f y) :=
    (path ht).mpr (shift hw (a := y) fun _ => rfl)
  have hi : Primrec fun z : ℕ × ℕ => z.1+z.2 := by fun_prop
  exact ⟨fun y => send D (f y),fun y => plays D (h y),fun _ _ => rfl,
    fun hc => sends D h (hc.comp hi.to_comp)⟩

end Queue

end Attainable
end
