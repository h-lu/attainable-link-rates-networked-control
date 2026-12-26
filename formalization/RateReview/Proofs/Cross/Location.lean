module

public import RateReview.Proofs.Cross.Lower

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

def locate (c : Bits) (i : ℕ) :=
  cursor (fun j => c (atRow clk.boot j)) (i+1) - 1

def offset (c : Bits) (k l : ℕ) :=
  cursor (fun j => c (point clk.boot (k+j))) (l+1)

def Address (F : Pair g) (r : Inputs g Bool) (b : Bool) (i : ℕ) (c : Bits) :=
  ∀ j ≤ i, c (atRow clk.boot j) = start F r clk.boot b j ∧
    c (point clk.boot j) = mark F r clk.boot b j

theorem locate_eq (ha : Address F r b (k+l) c) (hc : Chosen F r clk.boot b k l) :
    locate c (k+l) = k := by
  unfold locate
  suffices he : cursor (fun j => c (atRow clk.boot j)) (k+l+1) = k+1 by omega
  induction l with
  | zero => simp [cursor,Probe.update,(ha k le_rfl).1,hc.1]
  | succ l ih =>
    rw [cursor,Probe.update]
    rw [(ha _ le_rfl).1,← Nat.add_assoc,hc.2 l (by omega)]
    exact ih (fun j hj => ha _ (by omega)) ⟨hc.1,fun i hi => hc.2 i (by omega)⟩

theorem offset_eq (ha : Address F r b (k+l) c) :
    offset c k l = cursor (query F r clk.boot k b) (l+1) := by
  unfold offset
  have he (i) (hi : i ≤ l+1) : cursor (fun j => c (point clk.boot (k+j))) i =
      cursor (query F r clk.boot k b) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [cursor,cursor,ih (by omega),(ha _ (by omega : k+i ≤ k+l)).2]
      rfl
  exact he _ le_rfl

def lookup (D : Law S A E) (V : ℕ → ℕ → A) (c : Bits) (i : ℕ) :=
  let k := locate c i
  let l := i-k
  (V k l,E.view (D.state (V k) l) (offset c k l))

omit [Fintype A] [Nonempty A] in
theorem lookup_eq (D : Law S A E) (V : ℕ → ℕ → A) (ha : Address F r b (k+l) c)
    (hc : Chosen F r clk.boot b k l) :
    lookup D V c (k+l) = (V k l,answer D (V k) (query F r clk.boot k b) l) := by
  simp only [lookup,locate_eq ha hc,Nat.add_sub_cancel_left,offset_eq ha,Probe.answer]

def display (D : Law S A E) (V : ℕ → ℕ → A) (v : Token.Trace) (l : List Bool) : Label E A :=
  let t := l.length-1
  let c := fun i => l.getD i false
  let m := lookup D V c (Frame.rank clk t)
  ⟨Frame.stream clk v t,c t,m.1,m.2⟩

end Cross

end Attainable
end
