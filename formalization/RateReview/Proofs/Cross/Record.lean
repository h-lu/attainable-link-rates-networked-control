module

public import RateReview.Proofs.Cross.Monitor

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d h : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

variable [Fintype A] {L : MovesAt g E A}

abbrev book (F : Pair g) (D : Law S A E) (out : A → Token.Symbol) r L t :=
  (test F D out).record r L t

def readback (F : Pair g) (D : Law S A E) (out : A → Token.Symbol) (r : Inputs g Bool)
    (L : MovesAt g E A) (t : ℕ) (v : Site g) : Memory E A :=
  let M := (test F D out).watch
  M.trace r L t v M.top

theorem before (t v) (hn : (L t v).time ≠ Frame.Tick.start) :
    (book F D out r L t v).2.1 = readback F D out r L t v :=
  (test F D out).watch.prior_loop rfl (decide_eq_false hn) _ _

theorem restart (t v) (hn : (L t v).time = Frame.Tick.start) :
    (book F D out r L t v).2.1 = (none,none,none) :=
  (test F D out).watch.prior_reset (decide_eq_true hn) _ _

theorem after (t v) : readback F D out r L (t+1) v =
    step F (L t v) (book F D out r L t v).2.1 (r t v) := rfl

omit [Fintype A] in
theorem pivot (he : Echo F r L z) (t) (hd : due (z t) false = 2) :
    first F (L t F.pivot) (r t F.pivot) = raw F r t false := by
  rw [first]
  split
  · next h => rw [h]; rfl
  next h =>
    have hh : F.pivot = F.head false := F.along.resolve_left h
    rw [hh]; exact he _ _ hd

theorem gate (D : Law S A E) (out) (hs : Sync L z) (he : Echo F r L z) (t) :
    (readback F D out r L t F.pivot).2.1 = status F z r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [after,status,step]
    dsimp only
    rw [hs]
    cases ht : z t with
    | wait => rfl
    | row i x y =>
      have hn : (L t F.pivot).time ≠ Frame.Tick.start := by rw [hs,ht]; intro h; cases h
      rw [before _ _ hn,ih]
      by_cases hd : i.val < 2
      · rw [pivot he t (by rw [ht]; exact full hd _)]
        rfl
      simp only [advance,ite_eq_right (by omega : i.val ≠ 0),ite_eq_right (by omega : i.val ≠ 1)]

theorem saved (D : Law S A E) (out) (r) (hs : Sync L z) (t) :
    (readback F D out r L t (F.head false)).2.2 = past F z L t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [after,past,step]
    dsimp only
    rw [hs]
    cases ht : z t with
    | wait => rfl
    | row i x y =>
      have hn : (L t (F.head false)).time ≠ Frame.Tick.start := by rw [hs,ht]; intro h; cases h
      rw [before _ _ hn,ih]

end Cross

end Attainable
end
