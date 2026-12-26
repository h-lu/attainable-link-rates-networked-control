module

public import RateReview.Proofs.Cross.Algorithm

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

def inbox (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r b) :=
  fun i => readBit F ch (F.head b) (ch.received (protocol F ch D V v) r (F.head b) i)

omit [Nonempty A] in
theorem incoming (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V r)
    (hd : due (Frame.stream clk v t) b = 2) : inbox F ch D V v r b t = raw F r t b := by
  rw [inbox,readBit,port_eq,Channel.received,Equiv.apply_symm_apply,
    ite_eq_left (show (g.links.get (F.port b)).2 = (F.head b).val from rfl),packet,send,
    price,hd,route_eq]
  change decide (Fan.amount 2 (raw F r t b) = 2) = raw F r t b
  cases raw F r t b <;> rfl

theorem echo (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r) :
    Echo F r (execution F ch D V v r) (Frame.stream clk v) := by
  intro t b hd
  rw [moves]
  simp only [display,length_initial,Nat.add_sub_cancel]
  rw [getD_initial (by omega)]
  exact incoming ch D V r hd

omit [Nonempty A] in
theorem address (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r b i) :
    Address F r b i (logBits (initial (inbox F ch D V v r b) (point clk.boot i+1))) := by
  intro j hj
  have hi : point clk.boot j < point clk.boot i+1 := by unfold point atRow; omega
  have h₀ : atRow clk.boot j < point clk.boot i+1 := by unfold point atRow; omega
  rw [logBits,logBits,getD_initial h₀,getD_initial hi]
  constructor
  · apply incoming
    rw [show Frame.stream clk v (atRow clk.boot j) = .row 0 (v j) (Branch.launch v j)
      from Frame.block clk v j 0]
    rfl
  apply incoming
  rw [show Frame.stream clk v (point clk.boot j) = .row 1 (v j) (Branch.launch v j)
    from Frame.block clk v j 1]
  rfl

theorem reply (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v)
    (hc : Chosen F r clk.boot b k l) :
    let a := report F (execution F ch D V v r) clk.boot b (k+l)
    (a.cmd,a.cell) = (V k l,Probe.answer D (V k) (query F r clk.boot k b) l) := by
  have hr : Frame.rank clk (point clk.boot (k+l)) = k+l := (Frame.rank_pos clk _ 1).1
  dsimp only
  rw [report,moves]
  simp only [display,length_initial,Nat.add_sub_cancel,hr]
  exact lookup_eq D V (address F ch D V v r b _) hc

end Cross

end Attainable
end
