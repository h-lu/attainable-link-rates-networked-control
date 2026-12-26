module

public import RateReview.Proofs.Queue.Order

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

abbrev Command := Symbol × D.Command

def law : Law (D.State × List Symbol) (Command D) (D.engine.screen.prod tape) where
  valid c s := (D.law.valid c.2 s.1 ∧ c.2.2.1 ≠ none) ∧ check (D.event c.2) s.2
  apply c s := (D.law.apply c.2 s.1,update c.1 (D.event c.2) s.2)
  tests c := (((D.law.tests c.2).and (D.engine.screen.constant _)).fst tape).and
    ((tests (D.event c.2)).snd _)
  writes c := ((D.law.writes c.2).imp (Q := fun s => D.law.valid c.2 s ∧ c.2.2.1 ≠ none)
    (fun _ h => h.1)).prod (writes c.1 (D.event c.2))

theorem state (u : ℕ → Command D) (t) :
    (law D).state u t =
      (D.law.state (Prod.snd ∘ u) t,waiting (D.event ∘ Prod.snd ∘ u) (Prod.fst ∘ u) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Law.state,ih,Law.state,waiting]
    rfl

theorem playing (u : ℕ → Command D) :
    (law D).Plays u ↔ D.law.Plays (Prod.snd ∘ u) ∧ (∀ t, (u t).2.2.1 ≠ none) ∧
      ∀ t, check (D.event (u t).2) (waiting (D.event ∘ Prod.snd ∘ u) (Prod.fst ∘ u) t) := by
  unfold Law.Plays
  simp only [state]
  simp only [law,forall_and,Function.comp_apply,and_assoc]

theorem accepts {u : ℕ → Command D} (hu : (law D).Plays u) :
    M.accepts 0 (Prod.fst ∘ u) := by
  obtain ⟨hw,hn,hq⟩ := (playing D u).mp hu
  obtain ⟨hg,hc⟩ := Walk.recover hw
  have ho : (Walk.ofPlays (Prod.snd ∘ u)).Opens 0 := ⟨by simp,hn 0⟩
  obtain ⟨f,p,hr⟩ := Walk.read ho hg
  have ht : Timing (D.event ∘ Prod.snd ∘ u) 0 f p := by
    rw [← hc]
    exact hr.time
  rw [(faithful ht).mp hq]
  exact hr.valid

def send (w : Trace) (t : ℕ) : Command D := (w t,(D.produce 0 w).commands t)

theorem plays (hw : M.accepts 0 w) : (law D).Plays (send D w) := by
  obtain ⟨p,hp⟩ := D.runs hw
  rw [playing]
  refine ⟨D.plays hw,fun t => ?_,(faithful hp.time).mpr rfl⟩
  change D.request 0 w t _ ≠ none
  simp [Mission.Solver.request]

end Queue

end Attainable
end
