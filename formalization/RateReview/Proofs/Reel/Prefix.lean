module

public import RateReview.Proofs.Reel.Player
public import RateReview.Proofs.Relay.Prefix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay


variable {Y A : Type}

theorem same_state {z z' : ℕ → Edit Y} {i} (h : ∀ t < i, z t = z' t) :
    state z i = state z' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state,state,ih (by exact fun t ht => h t (by omega)),h i (by omega)]

variable [Fintype A] [Fintype Y] {M : Mission A} {D : M.Solver}
    {e : A → Edit Y} {u : ℕ → Key D Y} {N : ℕ}

theorem pad (ht : ∀ m, ∃ a, M.good a m) (h : (play D e).Through u N) :
    ∃ j b f p, Timing b (2*j) f p ∧ M.accepts (2*j) f ∧
      ∀ t < N, tick D (u t) = b t ∧ output (u t) = project e b t := by
  let z (i) := (u i).1
  let W := Walk.ofPlays z
  have hs (i) (hi : i < N) : (pair D.law D.event).valid (z i)
      ((pair D.law D.event).state z i) := ((valid _ _ u i).mp (h i hi)).1
  have hz (i) (hi : i < N) : D.law.valid (z i) (D.law.state z i) := by
    rw [← pair_state D.law D.event z]
    exact (hs i hi).1
  have hw (i) (hi : i < N) : W.legal i := ((D.engine.valid_iff _ _).mp (hz i hi)).1
  have hev (i) (hi : i < N) : tick D (u i) = W.event i :=
    congrArg D.event ((D.engine.valid_iff _ _).mp (hz i hi)).2
  suffices ∃ j b f p, (∀ t < N, b t = W.event t) ∧
      Timing b (2*j) f p ∧ M.accepts (2*j) f by
    obtain ⟨j,b,f,p,hb,hc,hf⟩ := this
    have ha t ht := (hev t ht).trans (hb t ht).symm
    refine ⟨j,b,f,p,hc,hf,fun t ht => ⟨ha t ht,?_⟩⟩
    unfold output project
    rw [← ((valid _ _ u t).mp (h _ ht)).2,run,run]
    congr 3
    apply same_state
    exact fun i hi => congrArg (edit e) (ha i (hi.trans ht))
  by_cases ho : ∃ t < N, W.ask t ≠ none
  · let n := Nat.find ho
    have hn : n < N := (Nat.find_spec ho).1
    have hop : W.Opens n := ⟨fun i hi => by
      by_contra hh
      exact Nat.find_min ho hi ⟨hi.trans hn,hh⟩,(Nat.find_spec ho).2⟩
    obtain ⟨hl,hstart,_,hr⟩ := Walk.loaded hop
    have ha (t) (hh : t ≤ n) : ((pair D.law D.event).state z t).2 = phase t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Law.state]
        change advance (tick D (u t)) _ = _
        rw [ih (by omega),advance,hev _ (by omega),(hl t hh).1,ite_eq_left rfl]
        apply Bool.eq_iff_iff.mpr
        simp [phase]; omega
    have hp := (hs n hn).2 ((hev _ hn).trans hstart)
    rw [ha n le_rfl] at hp
    simp [phase] at hp
    have he : n = 2*(n/2) := by omega
    refine ⟨n/2,?_⟩
    rw [← he]
    exact Walk.pad hw ht (fun t h _ => (hl t h).1) (fun _ => hstart) (fun _ => hr)
  · push Not at ho
    refine ⟨N,Walk.pad hw ht ?_ (by omega) (by omega)⟩
    intro i _ hi
    obtain ⟨s,hs,_⟩ := Walk.input_start (W := W) (i := i) (fun t h => ho t (h.trans hi))
    rw [W.label hs,ho i hi]; rfl

end Reel

end Attainable
end
