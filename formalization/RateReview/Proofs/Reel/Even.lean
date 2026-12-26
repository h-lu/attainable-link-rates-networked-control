module

public import RateReview.Proofs.Reel.Stop

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

def phase (i : ℕ) := decide (i%2=1)

def gate (x : Event A) (s : Bool) := x = .start → s = false

def advance (x : Event A) (s : Bool) := if x = .load then !s else s

def pair (D : Law S Y E) (read : Y → Event A) :
    Law (S × Bool) Y (E.prod (Screen.control false)) where
  valid c z := D.valid c z.1 ∧ gate (read c) z.2
  apply c z := (D.apply c z.1,advance (read c) z.2)
  tests c := ((D.tests c).fst _).and ((Screen.control_test _ _).snd _)
  writes _ := (D.writes _).prod (Screen.control_write false _ _)

variable {D : Law S Y E} {read : Y → Event A}
    {u : ℕ → Y} {n : ℕ} {f : ℕ → A} {p : ℕ → ℕ}

theorem pair_state (D : Law S Y E) (read : Y → Event A) (u : ℕ → Y) (t) :
    ((pair D read).state u t).1 = D.state u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Law.state,Law.state]
    exact congrArg (D.apply _) ih

theorem parity (D : Law S Y E) (h : Timing (read ∘ u) n f p) (t) :
    ((pair D read).state u t).2 = phase (min t n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Law.state]
    change advance ((read ∘ u) t) _ = _
    rw [ih,advance]
    rcases lt_trichotomy t n with h'|rfl|h'
    · rw [h.load _ h',ite_eq_left rfl]
      apply Bool.eq_iff_iff.mpr
      simp [phase]; omega
    · rw [h.start,ite_eq_right (by simp),min_self,min_eq_right (by omega)]
    obtain ⟨i,hi,hj⟩ := h.index _ h'
    have hn : (read ∘ u) t ≠ .load := by
      rcases hj.eq_or_lt with rfl|hj
      · rw [h.atTime]; simp
      · rw [h.wait _ _ hi hj]; simp
    rw [ite_eq_right hn,min_eq_right (by omega),min_eq_right (by omega)]

theorem pair_plays (h : Timing (read ∘ u) n f p) :
    (pair D read).Plays u ↔ D.Plays u ∧ ∃ j, n=2*j := by
  have hg (t) : (pair D read).valid (u t) ((pair D read).state u t) ↔
      D.valid (u t) (D.state u t) ∧ ((read ∘ u) t = .start → phase (min t n) = false) := by
    change _ ∧ gate _ _ ↔ _
    rw [parity D h,pair_state]; rfl
  constructor
  · intro hh
    have hn := ((hg n).mp (hh n)).2 h.start
    simp [phase] at hn
    exact ⟨fun i => ((hg i).mp (hh i)).1, n/2,by omega⟩
  · rintro ⟨hh,j,rfl⟩ t
    apply (hg t).mpr
    refine ⟨hh t,fun hs => ?_⟩
    rcases lt_or_ge t (2*j) with ht | ht
    · rw [h.load t ht] at hs; contradiction
    simp [phase,min_eq_right ht]

end Reel

end Attainable
end
