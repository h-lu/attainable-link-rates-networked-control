module

public import RateReview.Proofs.Fan.Exact

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

open Rhythm Offer Offerings Ledger Realize

variable {d : ℕ} {h β : ℚ} {x : Vec d} {p : Plant} {j : Pricing d} {s : Protocol p}
    {i : Fin d} {k n a t : ℕ} {w : Bool} {D : RangeData d} {q : Request d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R : Menu d} {f : Tape d} {B : Amount}

variable {g : Net} {a b : ℕ} {F : Fork g} {T : R.Solver}


def route (j : Pricing d) (z : Rhythm.Output d) (e : Link g) :=
  if hi : ∃ i, j i = e.val then Realize.alphabet hi.choose z else 2

theorem route_bounds (j : Pricing d) (z : Rhythm.Output d) (e : Link g) :
    1 ≤ route j z e ∧ route j z e ≤ 2 := by
  unfold route
  split
  · exact bound ..
  decide

theorem route_hit (hj : Function.Injective j) (z : Rhythm.Output d) (e : Link g)
    (hi : j i = e.val) : route j z e = Realize.alphabet i z := by
  have he : ∃ i, j i = e.val := ⟨i,hi⟩
  rw [route,dite_eq_left he,hj (he.choose_spec.trans hi.symm)]

theorem route_full (hj : OtherEdges g a b j) (z : Rhythm.Output d) (e : Link g)
    (he : e.val = a ∨ e.val = b) : route j z e = 2 := by
  have hn : ¬ ∃ i, j i = e.val := by
    rw [hj.2]
    tauto
  rw [route,dite_eq_right hn]

theorem designed {Q U : Type} [Fintype Q] [Fintype U] (w : Channel g Q U 2 p)
    (hj : OtherEdges g a b j) : BinaryDesign p j := by
  refine ⟨w.valid,w.common,hj.1,fun i => ?_⟩
  rw [w.graph]
  exact ((hj.2 _).mp ⟨i,rfl⟩).1

def load (hj : OtherEdges g F.a.val F.b.val j) (T : R.Solver) :
    Load F (Scroll.Plan.Cmd T) where
  size z e := route j (z.1.bind (Scroll.Plan.shows T)) e
  bounds _ _ := route_bounds ..
  full _ _ he := route_full hj _ _ (he.imp (congrArg Fin.val) (congrArg Fin.val))

abbrev Model (hj : OtherEdges g F.a.val F.b.val j) (T : R.Solver)
    (M : Speed.Meter I A) (P : Speed.Meter J C) (p : Plant) :=
  Fan.Realization (load (F := F) hj T) (Scroll.Plan.law T) (controller T M P) 0 p

variable {hj : OtherEdges g F.a.val F.b.val j} (hw : Model (F := F) hj T M P p)
include hw

theorem size (z : Guard.Call (Scroll.Plan.Cmd T)) (i : Fin d) :
    (load (F := F) hj T).size z (hw.toChannel.link (selected (designed hw.toChannel hj).2.2 i)) =
      Realize.alphabet i (z.1.bind (Scroll.Plan.shows T)) :=
  route_hit hj.1 _ _ rfl

end Fan

end Attainable
end
