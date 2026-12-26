module

public import RateReview.Proofs.Cross.Location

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

variable {V₀ : ℕ → ℕ → A} {c : Bits}

omit [Nonempty A] in
theorem regular_view (hp : ∀ k, D.Plays (V₀ k))
    (hc : Regular fun z : ℕ × ℕ => V₀ z.1 z.2) :
    Regular fun z : (ℕ × ℕ) × ℕ => E.view (D.state (V₀ z.1.1) z.1.2) z.2 := by
  let := finCode A
  let := finCode E.X
  let := finCode (View E.X)
  have hi := Slow.c_initial (f := fun z : ℕ × ℕ => V₀ z.1) Computable.snd
    (hc.code.comp (.pair (Computable.fst.comp .fst) .snd))
  exact regular (((Law.pr_cell (E := E)).to_comp.comp
    ((D.pr_row.to_comp.comp (hi.comp .fst)).pair .snd)).of_eq fun z =>
      ((hp z.1.1).through z.1.2).view z.2)

theorem regular_cursor {Y : Type} [Primcodable Y] {f : Y → Bits} {n : Y → ℕ}
    (hf : Computable fun z : Y × ℕ => f z.1 z.2) (hn : Computable n) :
    Computable fun y => cursor (f y) (n y) := by
  let step (z : Y × ℕ × ℕ) := Probe.update z.2.1 z.2.2 (f z.1 z.2.1)
  have hs : Computable step := by
    have h : Primrec fun z : ℕ × ℕ × Bool => Probe.update z.1 z.2.1 z.2.2 := by
      unfold Probe.update; fun_prop
    exact h.to_comp.comp (.pair (Computable.fst.comp .snd) (.pair (Computable.snd.comp .snd)
      (hf.comp (.pair .fst (Computable.fst.comp .snd)))))
  have hh := Queue.recur (u := fun y => cursor (f y)) hs (.const 0) (fun _ _ => rfl)
  exact hh.comp (.pair .id hn)

abbrev logBits (l : List Bool) (i : ℕ) := l.getD i false
def position (l : List Bool) := Frame.rank clk (l.length-1)
def begin (l : List Bool) := locate (logBits l) (position l)
def relative (l : List Bool) := position l-begin l
def column (l : List Bool) := offset (logBits l) (begin l) (relative l)

theorem p_position : Primrec position := by unfold position Frame.rank; fun_prop

theorem c_begin : Computable begin := by
  have hc := regular_cursor (f := fun l j => logBits l (atRow clk.boot j))
    (n := fun l => position l+1) (by unfold logBits atRow; fun_prop)
    (Primrec.succ.to_comp.comp p_position.to_comp)
  exact (show Primrec fun k : ℕ => k-1 by fun_prop).to_comp.comp hc

theorem c_rel : Computable relative :=
  (show Primrec fun z : ℕ × ℕ => z.1-z.2 by fun_prop).to_comp.comp (p_position.to_comp.pair c_begin)

theorem c_column : Computable column := by
  have hp : Primrec fun z : (List Bool × ℕ) × ℕ =>
      logBits z.1.1 (point clk.boot (z.2+z.1.2)) := by unfold logBits point atRow; fun_prop
  exact regular_cursor (f := fun l j => logBits l (point clk.boot (begin l+j)))
    (hp.to_comp.comp (.pair .id (c_begin.comp .fst))) (Primrec.succ.to_comp.comp c_rel)

omit [Nonempty A] in
theorem regular_display (hp : ∀ k, D.Plays (V₀ k))
    (hc : Regular fun z : ℕ × ℕ => V₀ z.1 z.2) (hv : Computable v) :
    Regular (display D V₀ v) := by
  have ht := (Merge.stream_regular clk (regular hv)).comp (show
    Computable fun l : List Bool => l.length-1 by clear * -; fun_prop)
  have hb : Regular fun l : List Bool => logBits l (l.length-1) :=
    regular (by clear * -; unfold logBits; fun_prop)
  have hr := hc.comp (c_begin.pair c_rel)
  have hq := (regular_view hp hc).comp ((c_begin.pair c_rel).pair c_column)
  exact (ht.pair (hb.pair (hr.pair hq))).map fun z => (⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩ : Label E A)

end Cross

end Attainable
end
