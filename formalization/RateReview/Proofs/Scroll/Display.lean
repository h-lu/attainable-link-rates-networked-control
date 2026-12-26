module

public import RateReview.Proofs.Scroll.Output
public import RateReview.Proofs.Grid.Guide

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {Y : Type} [Primcodable Y] [Fintype Y]

open Book


namespace Plan
variable {R : Plan Y}

abbrev Solver (R : Plan Y) := R.book.game.mission.Solver
abbrev Cmd (D : R.Solver) := Reel.Key D Y × Bool
def watch (e : Event (Key Y)) (s : Bool) := s || decide (e = .mark (press (Flip true)))
def step (D : R.Solver) (c : Reel.Key D Y) := watch (tick D c)
abbrev law (D : R.Solver) := Guide.law (play D update) false (step D)
def event (D : R.Solver) (c : Cmd D) := tick D c.1
def shows (D : R.Solver) (c : Cmd D) := Reel.output c.1
def armed (b : ℕ → Event (Key Y)) := Guide.state false watch b

variable {D : R.Solver} {u : ℕ → Cmd D} {b : ℕ → Event (Key Y)} {N : ℕ}

omit [Primcodable Y] [Fintype Y] in
theorem armed_iff (t) : armed b t = true ↔ ∃ i < t, b i = .mark (press (Flip true)) := by
  induction t with
  | zero => simp [armed,Guide.state]
  | succ t ih =>
    rw [armed,Guide.state]
    unfold armed at ih
    simp only [watch,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨i,h,h'⟩|h)
      · exact ⟨i,by omega,h'⟩
      exact ⟨t,by omega,h⟩
    rintro ⟨i,hi,he⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
    · exact .inr he
    exact .inl ⟨i,h,he⟩

theorem shown (h : (law D).Through u N) (ht : ∀ t < N, event D (u t) = b t) :
    ∀ t < N, (u t).2 = armed b t := by
  have he (t) (hi : t ≤ N) :
      Guide.state false (step D) (fun s => (u s).1) t = armed b t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Guide.state,ih (by omega),step,show tick D (u t).1 = _ from ht t hi]
      rfl
  intro t hi
  have hh := h t hi
  rw [Guide.joint] at hh
  exact hh.2.symm.trans (he _ hi.le)

theorem pad (h : (law D).Through u N) :
    ∃ b, Nonempty (Run R b) ∧
      ∀ t < N, event D (u t) = b t ∧ shows D (u t) = project update b t ∧
        (u t).2 = armed b t := by
  have hp : (play D update).Through (fun t => (u t).1) N := by
    intro t ht
    have hh := h t ht
    rw [Guide.joint] at hh
    exact hh.1
  obtain ⟨j,b,f,p,ht,hf,he⟩ := Reel.pad R.book.total hp
  have hv := Game.path_iff.mp hf
  obtain ⟨a,c,E,hc⟩ := Book.tale hv
  have hx := shown h (b := b) (fun t h => (he t h).1)
  exact ⟨b,⟨j,f,p,a,c,E,ht,hv,hc⟩,fun t h => ⟨(he _ h).1,(he _ h).2,hx _ h⟩⟩

theorem recover (h : (law D).Plays u) :
    (∀ i, event D (u i) = .load) ∨
    ∃ W : Run R (event D ∘ u), (Regular u → Regular W.f) ∧
      (PeriodicTail u → R.book.game.Stops W.f) := by
  rcases Reel.result (Guide.extract h).1 with h|⟨j,f,p,ht,hf,hr,hs⟩
  · exact .inl h
  have hv := Game.path_iff.mp hf
  obtain ⟨a,c,E,hc⟩ := Book.tale hv
  exact .inr ⟨⟨j,f,p,a,c,E,ht,hv,hc⟩,fun hu => hr (hu.map Prod.fst),
    fun hu => Game.stops_iff.mp (hs (Wire.period_map hu Prod.fst))⟩

theorem output (h : (law D).Plays u) (t) :
    shows D (u t) = project update (event D ∘ u) t :=
  Reel.project_eq (Guide.extract h).1 t

theorem latch (h : (law D).Plays u) (t) :
    (u t).2 = armed (event D ∘ u) t :=
  shown (h.through (t+1)) (fun _ _ => rfl) _ (by omega)

end Plan

end Scroll

end Attainable
end
