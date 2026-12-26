module

public import RateReview.Proofs.Reel.Player

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Script
open Effective Grid Relay Reel

variable {A X Y : Type} [Primcodable X]

structure Game (A X : Type) [Primcodable X] where
  start : ℕ → X
  allow : A → X → Prop
  act : A → X → X
  stop : A → Bool
  init : Computable start
  test : ∀ a, ComputablePred (allow a)
  step : ∀ a, Computable (act a)
  final : ∀ a x, allow a x → stop a = true → ∀ b, allow b (act a x) ↔ a = b

namespace Game
variable (G : Game A X)

def state (j : ℕ) (f : ℕ → A) : ℕ → X
  | 0 => G.start j
  | i+1 => G.act (f i) (state j f i)

def Path (j : ℕ) (f : ℕ → A) := ∀ t, G.allow (f t) (G.state j f t)
def Stops (f : ℕ → A) := ∃ t, G.stop (f t) = true

def pack (x : X) := 2 * Encodable.encode x + 1

def get (n : ℕ) : X :=
  if n%2=0 then G.start (n/2) else (Encodable.decode (n/2)).getD (G.start 0)

theorem unpack (x : X) : G.get (pack x) = x := by
  unfold get pack
  simp only [show (2*Encodable.encode x+1)%2 ≠ 0 by omega,ite_false,
    show (2*Encodable.encode x+1)/2 = Encodable.encode x by omega]
  simp

theorem c_get : Computable G.get := by
  unfold get
  exact c_ite (by fun_prop) (G.init.comp (by fun_prop)) (by fun_prop)

def next (a : A) (n : ℕ) :=
  if G.allow a (G.get n) then pack (G.act a (G.get n)) else 0

def mission : Mission A where
  next := G.next
  final := G.stop
  total a := c_ite (preimage (G.test _) G.c_get)
    ((show Primrec (pack (X := X)) by unfold pack; fun_prop).to_comp.comp
      ((G.step _).comp G.c_get)) (.const _)

def matchesAt (x : X) : Mission.Memory A → Prop
  | .inl n => G.get n = x
  | .inr a => G.stop a = true ∧ ∀ b, G.allow b x ↔ a = b

variable {G} {j : ℕ} {f : ℕ → A} {x : X} {m : Mission.Memory A}

theorem equivalent (h : G.matchesAt x m) (a) : G.mission.good a m ↔ G.allow a x := by
  cases m with
  | inl n =>
    change _ = _ at h
    change G.next a n ≠ 0 ↔ _
    simp [next,h,pack]
  | inr b => exact (h.2 _).symm

theorem maintains (h : G.matchesAt x m) {a} (ha : G.allow a x) :
    G.matchesAt (G.act a x) (G.mission.act a m) := by
  cases m with
  | inl n =>
    change G.get n = x at h
    change G.matchesAt _ (if G.stop a then .inr a else .inl (G.next a n))
    split
    · next hs => exact ⟨hs,G.final _ _ ha hs⟩
    simp only [matchesAt,next,h,ha,ite_true,unpack]
  | inr b =>
    have he := (h.2 a).mp ha
    subst b
    exact ⟨h.1,G.final _ _ ha h.1⟩

theorem tracked (h : G.Path j f ∨ G.mission.accepts (2*j) f) (t) :
    G.matchesAt (G.state j f t) (G.mission.state (2*j) f t) := by
  induction t with
  | zero => simp [state,Mission.state,matchesAt,get]
  | succ t ih => exact maintains ih (h.elim (fun ha => ha t) (fun hh => (equivalent ih _).mp (hh t)))

theorem path_iff : G.mission.accepts (2*j) f ↔ G.Path j f :=
  ⟨fun h i => (equivalent (tracked (.inr h) i) _).mp (h i),
    fun h i => (equivalent (tracked (.inl h) i) _).mpr (h i)⟩

theorem stops_iff : G.mission.freezes (2*j) f ↔ G.Stops f := by
  constructor
  · rintro ⟨i,a,ha⟩
    cases i with
    | zero => contradiction
    | succ i =>
      suffices ∃ t < i+1, G.stop (f t) = true from
        this.imp fun _ h => h.2
      generalize i+1 = k at *
      induction k generalizing a with
      | zero => contradiction
      | succ k ih =>
        rw [Mission.state] at ha
        cases he : G.mission.state (2*j) f k with
        | inr b =>
          obtain ⟨t,ht,h⟩ := ih b he
          exact ⟨t,by omega,h⟩
        | inl n =>
          rw [he,Mission.act] at ha
          split at ha
          · next hs => exact ⟨k,by omega,hs⟩
          contradiction
  · rintro ⟨t,ht⟩
    cases he : G.mission.state (2*j) f t with
    | inr b => exact ⟨t,b,he⟩
    | inl n => exact ⟨t+1,f t,by rw [Mission.state,he,Mission.act,
        ite_eq_left (show G.mission.final _ = true from ht)]⟩

end Game

end Script

end Attainable
end
