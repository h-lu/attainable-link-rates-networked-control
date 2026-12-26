module

public import RateReview.Proofs.Merge.Check

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}


def Synced (u : Moves g (Label g C A)) (z : ℕ → Tick C A) := ∀ t v, (u t v).z = z t

def Echo (L : Load F C E A) (r : Inputs g (K g)) (u : Moves g (Label g C A))
    (z : ℕ → Tick C A) :=
  ∀ t e, L.size (z t) e = 2 → (r t (src F.hg e) none = true ∨ ¬(slot E (z t) ∧ F.used e)) →
    received e (u t (dst F.hg e)) = r t (src F.hg e) (some e)

def pair (F : Join g) (u : Moves g (Label g C A)) : ℕ → Probe.Pair
  | 0 => label 0 0 0
  | t+1 => (u t F.sink).pair

def Step (F : Join g) (u : Moves g (Label g C A)) (z : ℕ → Tick C A) :=
  ∀ t, pair F u (t+1) = advance F (z t) (pair F u t) (u t F.sink).mail

variable [Fintype A]

def Tests (L : Load F C E A) (D : Law S A E) (r : Inputs g (K g)) (u : Moves g (Label g C A)) :=
  ∀ t, Test F D (record L D r u t)

variable (ha : Accept L D r u) (hs : ∀ t, (u t F.key).z = z t)
include ha

theorem tests : Tests L D r u := fun t => (((watch L D).ok ..).mp (ha t)).2.2.2

include hs

theorem sync : Synced u z := fun t v => ((((watch L D).ok ..).mp (ha t)).1 v).trans (hs t)

theorem echo : Echo L r u z := by
  intro t e
  rw [← hs]
  exact (((watch L D).ok ..).mp (ha t)).2.1 e

theorem initial : z 0 = Tick.start := by
  rcases (((watch L D).ok ..).mp (ha 0)).2.2.1 with h|⟨x,hx,_⟩
  · exact (hs 0).symm.trans h.1
  rw [prior_zero] at hx
  contradiction

theorem next_step (hn : z (t+1) ≠ Tick.start) :
    Follows (z t) (z (t+1)) ∧
    pair F u (t+1+1) = advance F (z (t+1)) (pair F u (t+1)) (u (t+1) F.sink).mail := by
  rcases (((watch L D).ok ..).mp (ha (t+1))).2.2.1 with h|⟨x,hx,hf,he⟩
  · exact (hn ((hs _).symm.trans h.1)).elim
  rw [prior_some (by rw [sync ha hs]; exact hn)] at hx
  obtain rfl := Option.some.inj hx
  rw [← hs (t+1),← sync ha hs t F.sink]
  exact ⟨hf,he⟩

theorem valid : Frame.Valid z := by
  refine ⟨initial ha hs,fun t => ?_⟩
  by_cases hn : z (t+1) = Tick.start
  · rw [hn]; cases z t <;> simp [Tick.start,Follows]
  exact (next_step ha hs hn).1

theorem step : Step F u z := by
  intro t
  by_cases hn : z t = Tick.start
  · rw [hn]
    change (u t F.sink).pair = label 0 0 0
    rcases (((watch L D).ok ..).mp (ha t)).2.2.1 with h|⟨x,hx,_,he⟩
    · exact h.2
    have hh : tag F (record L D r u t) = Tick.start := (hs _).trans hn
    rw [hh] at he
    exact he
  cases t with
  | zero => exact (hn (initial ha hs)).elim
  | succ t => exact (next_step ha hs hn).2

omit ha hs

theorem legal (hv : Frame.Valid z) (hh : Synced u z) (he : Echo L r u z)
    (hp : Step F u z) (ht : Tests L D r u) : (watch L D).watch.LegalMoves r u := by
  refine ⟨fun v => decide_eq_true ((hh 0 v).trans hv.first),fun t =>
    ((watch L D).ok ..).mpr ⟨fun v => (hh t v).trans (hh t F.key).symm,?_,?_,ht t⟩⟩
  · intro e
    rw [show tag F (record L D r u t) = z t from hh ..]
    exact he t e
  rw [Correct,show tag F (record L D r u t) = z t from hh ..]
  by_cases hn : z t = Tick.start
  · have h := hp t
    rw [hn] at h
    exact .inl ⟨hn,h⟩
  cases t with
  | zero => exact (hn hv.first).elim
  | succ t =>
    refine .inr ⟨u t F.sink,prior_some (by rw [hh]; exact hn),?_,hp (t+1)⟩
    rw [hh]; exact hv.step t

end Merge

end Attainable
end
