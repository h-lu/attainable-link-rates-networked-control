module

public import RateReview.Proofs.Cross.Answers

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

def machine (E : Screen S) (A : Type) : Storage.Program (Label E A) Bool Bool :=
  fun a => Frame.delay clk (Token.timer id) a.time

abbrev Model (F : Pair g) (D : Law S A E) (out : A → Token.Symbol) (n : ℕ) (p : Plant) :=
  Implements (test F D out).watch (machine E A) (F.head false) 2 n p

omit [Fintype A] [Nonempty A] in
theorem machine_high (l : ℕ → Label E A) (n h t) :
    (machine E A).high n l h t = (Frame.delay clk (Token.timer id)).high n
      (fun i => (l i).time) h t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Storage.Program.high,Storage.Program.high,ih]; rfl

theorem lower (W : Model F D out n p) (hr : Queue.Represents T D out)
    (ha : Duo.budget F.port p ∈ region p .reserve X) : Ternary.Branch T n := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨ρ,hρ,hl,hk⟩ := hs.1
  have ok : Success F W.toChannel s D out :=
    fun r i => (W.checked hl (hk (i+1)) hρ.one_le r).1
  have hp := ok.reports hl
  have hv := hp.time (blank g)
  have hc := hp.covers (blank g)
  obtain ⟨hz,u,B,he,hb⟩ := charged hs hv hc
  have hg := gap_of_radius hρ
  apply extract hr hs hv he hc (audited ok hl) _ hb
  apply Token.exact_of _ (hg.2.2 rfl)
  apply Frame.extract (Token.suitable _) hv he hz hg.1
  intro h t
  have hh := (W.checked hl (hk (t+1)) hρ.one_le (blank g)).2 h
  rw [machine_high] at hh
  exact hh

end Cross

end Attainable
end
