module

public import RateReview.Proofs.Relay.Mission

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Relay
open Effective Score Grid Counter


open Mission Phase
variable {A : Type} [Fintype A] {M : Mission A} {D : M.Solver}


structure Walk (D : M.Solver) where
  ask : ℕ → Option A
  pos : ℕ → D.State
  init : pos 0 = (input,0)
  next : ∀ i, pos (i+1) = D.engine.run (pos i) (ask i)

namespace Walk

variable (W : Walk D) {i j k : ℕ} {s t : Store} {a : A}


def commands (i) := D.engine.command (W.pos i) (W.ask i)
def event (i) := D.event (W.commands i)
def legal (i) := D.engine.allowed (W.pos i) (W.ask i)
def Good := ∀ i, W.legal i

theorem state (i) : D.law.state W.commands i = W.pos i := by
  induction i with
  | zero => exact W.init.symm
  | succ i ih => rw [Law.state,ih,W.next]; rfl

theorem plays (h : W.Good) : D.law.Plays W.commands := by
  intro i
  rw [state,D.engine.valid_iff]
  exact ⟨h i,rfl⟩

def ofPlays (u : ℕ → D.Command) : Walk D where
  ask i := (u i).2.1
  pos := D.law.state u
  init := rfl
  next _ := rfl

theorem recover {u : ℕ → D.Command} (h : D.law.Plays u) :
    (ofPlays u).Good ∧ (ofPlays u).commands = u := by
  have hi (i) := (D.engine.valid_iff _ _).mp (h i)
  exact ⟨fun i => (hi i).1,funext fun i => (hi i).2.symm⟩

theorem step {q q' : Phase D} (h : W.pos i = (q,s))
    (he : execute s (D.instruction q (W.ask i)) = some (q',t)) :
    W.legal i ∧ W.pos (i+1) = (q',t) := by
  have hx : W.pos (i+1) = (q',t) := by
    rw [W.next,h]
    change (execute s (D.instruction q (W.ask i))).getD _ = _
    rw [he]; rfl
  refine ⟨?_,hx⟩
  rw [legal,Engine.allowed_iff,← W.next,hx,h]
  exact he

theorem label {q : Phase D} (h : W.pos i = (q,s)) :
    W.event i = D.event (D.engine.command (q,s) (W.ask i)) := by
  rw [event,commands,h]
  rfl

def Idle (i j : ℕ) :=
  i ≤ j ∧ ∀ t, i ≤ t → t < j → W.legal t ∧ W.event t = .wait

variable {W}

theorem idle_one (h : W.legal i) (he : W.event i = .wait) : W.Idle i (i+1) :=
  ⟨by omega,fun t h₁ h₂ => by rw [show t = i by omega]; exact ⟨h,he⟩⟩

theorem Idle.trans (h : W.Idle i j) (h' : W.Idle j k) : W.Idle i k := by
  refine ⟨h.1.trans h'.1,fun t h₁ h₂ => ?_⟩
  rcases lt_or_ge t j with ht|ht
  · exact h.2 t h₁ ht
  exact h'.2 t ht h₂

theorem idle_block {q q' : Phase D} (h : W.pos i = (q,s))
    (he : execute s (D.instruction q (W.ask i)) = some (q',t))
    (hh : D.event (D.engine.command (q,s) (W.ask i)) = .wait) :
    W.Idle i (i+1) ∧ W.pos (i+1) = (q',t) :=
  ⟨idle_one (W.step h he).1 ((W.label h).trans hh),(W.step h he).2⟩

theorem compute {q : (D.code a).Q} (h : Ends (D.code a) q s t)
    (hx : W.pos i = (work a q,s)) :
    ∃ j, W.Idle i j ∧ W.pos j = (test a,t) := by
  induction h generalizing i with
  | done hs =>
    obtain ⟨hi,he⟩ := idle_block (q' := test a) (t := _) hx
      (by rw [Solver.instruction,attach_step,show execute _ _ = _ from hs]; rfl) rfl
    exact ⟨_,hi,he⟩
  | @more q p s u t he h ih =>
    obtain ⟨hi,hp⟩ := idle_block (q' := work a p) (t := u) hx
      (by rw [Solver.instruction,attach_step,show execute _ _ = _ from he]) rfl
    obtain ⟨j,hj,hz⟩ := ih hp
    exact ⟨j,hi.trans hj,hz⟩

end Walk


end Relay

end Attainable
end
