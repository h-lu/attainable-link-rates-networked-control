module

public import RateReview.Proofs.Cross.Compute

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

def portAt (F : Pair g) (v : Site g) := decide (v=F.head true)
def route (F : Pair g) (e : Link g) := decide (e=F.port true)

theorem port_eq (F : Pair g) (b) : portAt F (F.head b) = b := by
  cases b <;> simp [portAt,F.inject.eq_iff]

theorem route_eq (F : Pair g) (b) : route F (F.port b) = b := by
  cases b <;> simp [route,F.diff]

def send (F : Pair g) (q : Pulse) (e : Link g) (x : Letter Bool) :=
  Fan.amount (size F q e) (x (route F e))

def readBit (F : Pair g) (ch : Channel g Bool (Label E A) 2 p)
    (a : Site g) (m : Mail p) := decide (m (ch.link.symm (F.port (portAt F a))) = 2)

def protocol (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E)
    (V : ℕ → ℕ → A) (v : Token.Trace) : Protocol p where
  clock e t := size F (Frame.stream clk v t) (ch.link e)
  send e l := send F (Frame.stream clk v (l.length-1)) (ch.link e)
      (Library.Scheme.sense (K := Bool) e (l.getLastD 0))
  act a l := aCode (display D V v (l.map (readBit F ch (ch.site a))))

omit [Nonempty A] in
theorem legal (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E)
    (V v) : Legal p (protocol F ch D V v) := by
  refine ⟨fun e t => ?_,fun e l _ => ?_,fun a l _ => ?_⟩
  · rw [ch.common.2]; exact Duo.bound ..
  · exact Fan.bounds _ _ (Duo.bound ..).1
  rw [ch.labels]; exact aCode_lt _

omit [Nonempty A] in
theorem packet (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r t e) :
    ch.packet (protocol F ch D V v) r t e =
      send F (Frame.stream clk v t) e (r t (src F.hg e)) := by
  rw [ch.packet_eq,initial_succ]
  simp only [protocol,List.length_append,List.length_singleton,length_initial,
    Nat.add_sub_cancel,Equiv.apply_symm_apply,Library.Scheme.sense,cleanReading,ch.raw]
  simp only [Direct.last]
  let : DecidableEq Bool := fun _ _ => Classical.propDecidable _
  rw [Nat.mod_eq_of_lt (aCode_lt _),action_code]

def execution (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r) :=
  ch.moves (protocol F ch D V v) r

theorem moves (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r t a) :
    execution F ch D V v r t a =
    display D V v (initial (fun i => readBit F ch a
      (ch.received (protocol F ch D V v) r a i)) (t+1)) := by
  rw [execution,ch.moves_eq]
  simp only [protocol,initial,List.map_map,Equiv.apply_symm_apply,action_code]
  rfl

theorem sync (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (D : Law S A E) (V v r) :
    Sync (execution F ch D V v r) (Frame.stream clk v) := by
  intro t a
  rw [moves]
  simp only [display,length_initial,Nat.add_sub_cancel]

end Cross

end Attainable
end
