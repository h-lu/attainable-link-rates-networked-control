module

public import RateReview.Proofs.Cross.Validity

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

variable {d : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

variable [Fintype A] {L : MovesAt g E A}

def point (d i : ℕ) := atRow d i+1
def start (F : Pair g) (r : Inputs g Bool) (d : ℕ) (b : Bool) (i : ℕ) :=
  raw F r (atRow d i) b
def mark (F : Pair g) (r : Inputs g Bool) (d : ℕ) (b : Bool) (i : ℕ) :=
  raw F r (point d i) b
def report (F : Pair g) (L : MovesAt g E A) (d : ℕ) (b : Bool) (i : ℕ) :=
  L (point d i) (F.head b)

def afterStart (F : Pair g) (z : Time) (r : Inputs g Bool) (d i : ℕ) :=
  status F z r (point d i)

variable {v : Token.Trace}

def Sequence (z : Time) (d N : ℕ) (v : Token.Trace) :=
  ∀ i < N, ∃ y, Frame.Block z (atRow d i) (v i) y

namespace Sequence

variable (h : Sequence z d N v)
include h

omit [Fintype A] in
theorem at_start (hi : i < N) (F : Pair g) (r) :
    afterStart F z r d i = enter (status F z r (atRow d i))
      (start F r d false i) (start F r d true i) := by
  obtain ⟨y,hy⟩ := h i hi
  rw [afterStart,point,status,show z (atRow d i) = .row 0 (v i) y from hy 0]
  rfl

omit [Fintype A] in
theorem at_end (hi : i < N) (F : Pair g) (r) :
    status F z r (atRow d (i+1)) =
      (afterStart F z r d i).map fun q => (false,
        q.2.step (mark F r d false i) (mark F r d true i)) := by
  obtain ⟨y,hy⟩ := h i hi
  rw [row_next,status,status,status,
    show z (atRow d i+1) = .row 1 (v i) y from hy 1,
    show z (atRow d i+2) = .row 2 (v i) y from hy 2,
    show z (atRow d i+3) = .row 3 (v i) y from hy 3]
  rfl

omit [Fintype A] in
theorem after_mark (hi : i+1 < N) (F : Pair g) (L : MovesAt g E A) :
    past F z L (point d (i+1)) =
      some ((report F L d false i).cmd,(report F L d false i).cell) := by
  obtain ⟨y,hy⟩ := h i (by omega)
  obtain ⟨x,hx⟩ := h (i+1) hi
  rw [point,past,show z (atRow d (i+1)) = .row 0 (v (i+1)) x from hx 0,
    row_next,past,past,past,
    show z (atRow d i+1) = .row 1 (v i) y from hy 1,
    show z (atRow d i+2) = .row 2 (v i) y from hy 2,
    show z (atRow d i+3) = .row 3 (v i) y from hy 3]
  rfl

omit [Fintype A] in
theorem inspect (hi : i < N) (ht : Tests F D out r L z) {fresh pair}
    (hg : afterStart F z r d i = some (fresh,pair)) :
    (report F L d false i).cmd = (report F L d true i).cmd ∧
    out (report F L d false i).cmd = v i ∧
    Rule D (report F L d false i).cmd (if fresh then none else past F z L (point d i))
      (pair.step (mark F r d false i) (mark F r d true i))
      (report F L d false i).cell (report F L d true i).cell.here := by
  obtain ⟨y,hy⟩ := h i hi
  exact ht (point d i) _ _ (hy 1) _ _ hg

end Sequence

end Cross

end Attainable
end
