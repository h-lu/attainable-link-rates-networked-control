module

public import RateReview.Proofs.Cross.Protocol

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

theorem pr_last : Primrec fun l : List ℕ => l.getLastD 0 := by
  apply (show Primrec fun l : List ℕ => l.getD (l.length-1) 0 by fun_prop).of_eq
  intro l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a _ => simp [List.getD]

omit [Nonempty A] in
theorem pr_readBit (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (a : Site g) :
    Primrec (readBit F ch a) := by
  let e := ch.link.symm (F.port (portAt F a))
  have hh : Primrec (fun m : Mail p => m e) := Primrec.fin_app.comp .id (.const e)
  exact (Primrec.eq.comp hh (.const 2)).decide

omit [Nonempty A] in
theorem algorithm (F : Pair g) (ch : Channel g Bool (Label E A) 2 p)
    (hp : ∀ k, D.Plays (V₀ k)) (hc : Regular fun z : ℕ × ℕ => V₀ z.1 z.2) (hv : Computable v) :
    Algorithmic (protocol F ch D V₀ v) := by
  have hs := Merge.stream_regular clk (regular hv)
  refine ⟨fun e => hs.read (fun q => size F q (ch.link e)),fun e => ?_,fun a => ?_⟩
  · let := finCode (Letter Bool)
    have hr := regular (((Library.Scheme.pr_sense ch e).comp pr_last).to_comp)
    have ht : Primrec fun l : List ℕ => l.length-1 := by clear * -; fun_prop
    exact ((hs.comp ht.to_comp).pair hr).read fun z => send F z.1 (ch.link e) z.2
  have hr : Primrec (fun l : List (Mail p) => l.map (readBit F ch (ch.site a))) := by
    have h := pr_readBit F ch (ch.site a)
    clear * - h
    fun_prop
  exact ((regular_display hp hc hv).comp hr.to_comp).read aCode

end Cross

end Attainable
end
