module

public import RateReview.Proofs.Offer.Accept

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}


variable {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
  {τ : Attainable.Row} {δ : ℝ}

variable {R : Menu d} {D : R.Solver} {u : ℕ → Option (Plan.Cmd D)} {v : ℕ → Plan.Cmd D}

def now {R : Menu d} (D : R.Solver) (c : Plan.Cmd D) :=
  decideOp R.en (Plan.event D c) c.2

def controller (D : R.Solver) (M : Meter I A) (P : Meter J C) :
    Storage.Program (Option (Plan.Cmd D)) (H A C) (I ⊕ J) :=
  fun c => program M P ((c.map (now D)).getD .off)

def transmit (D : R.Solver) (u : ℕ → Option (Plan.Cmd D)) : Tape d :=
  fun t => (u t).bind (Plan.shows D)

theorem clears (D : R.Solver) (M : Meter I A) (P : Meter J C) (v) :
    (controller D M P).Clears (Branch.launch v) :=
  fun _ => Storage.Step.clears_off

theorem forgets (h : R.en = false) (D : R.Solver) (M : Meter I A) (P : Meter J C) (a b) :
    (controller D M P a b).Clears := by
  cases a with
  | none => exact Storage.Step.clears_off
  | some c =>
    have ho : now D c = .off := by simp [now,decideOp,h]
    simp only [controller,Option.map_some,ho,Option.getD_some,program]
    exact Storage.Step.clears_off

theorem source (v : ℕ → Plan.Cmd D) (hv : (Plan.law D).Plays v) (t) :
    now D (v t) = actions R (Plan.event D ∘ v) t := by rw [now,Plan.latch hv t]; rfl

theorem depend {x y : Gauge.V I J} (he : Storage.data x = Storage.data y)
    (a b) : Storage.Step.high 0 x (program M P a b) =
      Storage.Step.high 0 y (program M P a b) := by
  cases a <;> rcases b with ((_ | a)|(_ | c)) <;>
    simp [program,pushL,pushR,Storage.Step.pause,he]

theorem segment_high (hv : Branch.Segment u k N v) {h : ℕ → H A C} (ht : t < N) :
    (controller D M P).high 0 u h (k+(t+1)+1) =
      X M P (now D ∘ v) (fun i => h (k+(i+1))) (t+1) := by
  induction t with
  | zero =>
    change (controller D M P).high 0 u h (k+1+1) = _
    rw [Storage.Program.high,Storage.Program.high, hv.1,hv.2 0 ht,X,Storage.Program.high]
    exact depend (M := M) (P := P) (x := Storage.Step.high 0 _ .off) (y := 0)
      (by rw [Storage.Step.high_off,Storage.data_pair]; rfl) _ _
  | succ t ih =>
    rw [Storage.Program.high,show k+(t+1+1) = k+(t+1)+1 by omega,ih (by omega)]
    rw [show k+(t+1)+1 = k+(t+1+1) by omega,hv.2 _ ht]
    rfl

theorem segment_safe (hv : Branch.Segment u k N v) (hp : (controller D M P).Pass 0 u δ) :
    Through M P (now D ∘ v) δ N := by
  intro h t ht
  let g i := h (i-(k+1))
  have hh := hp g (k+(t+1))
  rw [segment_high hv ht,show (fun i => g (k+(i+1))) = h from
    funext fun i => congrArg h (by omega)] at hh
  exact hh

theorem launch_safe (hv : (Plan.law D).Plays v)
    (hp : Pass M P (actions R (Plan.event D ∘ v)) (margin τ)) :
    (controller D M P).Pass 0 (Branch.launch v) (margin τ) := by
  rw [← show (now D ∘ v) = _ from funext (source v hv)] at hp
  intro h t
  cases t with
  | zero =>
    rw [Storage.Program.high]
    change Storage.Step.high 0 _ (.off : Storage.Step (I ⊕ J)) none ≤ _
    rw [Storage.Step.high_off]
    change (1:ℝ) ≤ _
    linarith [(gap τ).2.1]
  | succ t =>
    have hs : Branch.Segment (Branch.launch v) 0 (t+1) v :=
      ⟨rfl,fun i _ => by rw [zero_add]; rfl⟩
    rw [← Nat.zero_add (t+1),segment_high hs (Nat.lt_succ_self t)]
    exact hp _ _

end Offer

end Attainable
end
