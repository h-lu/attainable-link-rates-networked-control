module

public import RateReview.Proofs.Cross.Experiments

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

variable {v : Token.Trace}

variable [Nonempty A] {ch : Channel g Bool (Label E A) 2 p}

namespace Sample
variable (H : Sample F ch s D out d N)
include H

theorem quiet (ht : t < d+4*N) : Quiet F ch s Label.time d t :=
  fun i ha hi => H.cheap i ha (hi.trans_lt ht)

theorem frames_for (x : Trial) :
    Sequence (track F (actions ch s d x)) d N (word (line F ch s) d) := by
  intro i hi
  obtain ⟨y,hy⟩ := H.frames _ hi
  refine ⟨y,fun j => ?_⟩
  have ht : atRow d i+j.val < d+4*N := by
    have : j.val < 4 := j.isLt
    unfold atRow; omega
  exact (H.reports.fixed (H.quiet ht) (silent g d x)).trans (hy j)

theorem inspected (hi : i < N) (x : Trial) :
    (response F ch s d x false i).cmd = (response F ch s d x true i).cmd ∧
    out (response F ch s d x false i).cmd = word (line F ch s) d i ∧
    Rule D (response F ch s d x false i).cmd
      (old (fun j => (response F ch s d x false j).cmd)
        (fun j => (response F ch s d x false j).cell) i)
      (compareAt (x false) (x true) (i+1)) (response F ch s d x false i).cell
        (response F ch s d x true i).cell.here := by
  have hs := H.frames_for x
  have hv := H.ok (trial g d x)
  have ht := ((verified (synchronized hv)).mp hv).2.2
  have hm := hs.active (by omega : 0+i < N) (choose_zero F d x i)
  have hh := hs.inspect (by omega : 0+i < N) ht hm
  rw [hs.history F _ (by omega),← next_pair,paired,query_eq,query_eq] at hh
  simp only [zero_add] at hh
  exact hh

theorem one_side (hi : i < N) {x y : Trial} (h : x b = y b) :
    response F ch s d x b i = response F ch s d y b i :=
  H.reports.action (H.quiet (t := point d i) (by unfold point atRow; omega))
    (silent g d x) (silent g d y) (agree F h d _)

theorem common (hi : i < N) (x : Trial) :
    (response F ch s d x false i).cmd = reference F ch s d i := by
  let y : Trial := fun b => if b then fun _ => false else x false
  let z : Trial := fun _ _ => false
  have h₁ := H.one_side hi (x := x) (y := y) (b := false) rfl
  have h₂ := H.one_side hi (x := y) (y := z) (b := true) rfl
  rw [h₁,(H.inspected hi y).1,h₂,← (H.inspected hi z).1]
  rfl

theorem private_cell (hi : i < N) (x : Trial) (b : Bool) :
    (response F ch s d x b i).cell = cell F ch s d b (x b) i :=
  congrArg Label.cell (H.one_side hi (y := fun _ => x b) rfl)

end Sample
namespace Sample
variable (H : Sample F ch s D out d N)
include H

theorem fair (hi : i < N) :
    Fair D (reference F ch s d) (cell F ch s d false)
      (fun b t => (cell F ch s d true b t).here) i := by
  intro a b
  let x : Trial := fun j => if j then b else a
  have hh := (H.inspected hi x).2.2
  rw [H.common hi,H.private_cell hi,H.private_cell hi] at hh
  cases i with
  | zero => exact hh
  | succ i =>
    rw [old] at hh
    rw [H.common (by omega),H.private_cell (by omega)] at hh
    exact hh

theorem through : D.Through (reference F ch s d) N := by
  intro i hi
  exact (Probe.recover (t := i) (fun _ hj => H.fair (hj.trans_lt hi))).1 i (by omega)

theorem projects (hi : i < N) : out (reference F ch s d i) = word (line F ch s) d i :=
  (H.inspected hi (fun _ _ => false)).2.1

end Sample

theorem audited (h : Success F ch s D out) (hl : Legal p s) :
    Audited F ch s (line F ch s) D out := by
  intro d N hr hc
  have hh : Sample F ch s D out d N := ⟨h,h.reports hl,hr,hc⟩
  exact ⟨_,hh.through,fun _ => hh.projects⟩

end Cross

end Attainable
end
