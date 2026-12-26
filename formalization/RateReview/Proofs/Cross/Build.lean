module

public import RateReview.Proofs.Cross.Honest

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

theorem lawful (F : Pair g) (ch : Channel g Bool (Label E A) 2 p) (r)
    (hp : ∀ k, D.Plays (V₀ k)) (ho : ∀ k i, out (V₀ k i) = v (k+i)) :
    (test F D out).watch.LegalMoves r (execution F ch D V₀ v r) := by
  have hs := sync F ch D V₀ v r
  refine ⟨fun a => decide_eq_true ?_,(verified hs).mpr
    ⟨Frame.valid _ _,echo _ _ _ _ _ _,trust _ _ _ hp ho⟩⟩
  exact (hs 0 a).trans (Frame.valid clk v).first

theorem secure (W : Model F D out n p) (hp : ∀ k, D.Plays (V₀ k))
    (ho : ∀ k i, out (V₀ k i) = v (k+i)) (ht : Token.Timed n v) :
    Safe p .reserve (protocol F W.toChannel D V₀ v) := by
  refine W.secure (legal ..) (Token.gap clk n) (fun r => lawful _ _ r hp ho) ?_ ?_
  · intro r h
    change (Frame.delay clk (Token.timer id)
      (execution F W.toChannel D V₀ v r 0 (F.head false)).time h).Clears
    rw [sync F W.toChannel D V₀ v r]
    exact Frame.clear _ (Frame.valid clk v) h
  intro r h t
  rw [machine_high]
  have hh : (fun i => (W.toChannel.moves (protocol F W.toChannel D V₀ v) r i (F.head false)).time) =
      Frame.stream clk v := funext fun i => sync F W.toChannel D V₀ v r i _
  rw [hh]
  exact Token.pass (p := id) (v := v) clk ht h t

theorem upper (W : Model F D out n p) (hr : Queue.Represents T D out) (hx : X ≠ .S)
    (d : Ternary.Samples T X n) : Duo.budget F.port p ∈ region p .reserve X := by
  obtain ⟨V,hp,ho,hc⟩ := hr.produce _ (Token.legal d)
  have hh := secure W hp ho (Token.timed n d.data)
  have ha := Queue.high (C := clk) (out := id) (f := Token.write n d.data) rfl
    (Token.affordable d)
  refine Duo.attain W.toChannel F.diff hx ?_ hh ?_ ha
  · intro e t
    change size F _ (W.toChannel.link (W.toChannel.link.symm e)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  intro h
  have ht := Token.effective n (d.effective h)
  exact algorithm F W.toChannel hp (hc ht) ht

theorem realizes (ha : Geometry.Available shape) (F : Pair g) : Duo.Realizes F.port shape := by
  intro S A _ _ E D out T hr
  obtain ⟨p,hp,hw⟩ := Wire.assemble ha F.hg (test F D out).watch (machine E A)
    (F.head false) (le_refl 2)
  refine ⟨p,hp,fun n => ?_⟩
  obtain ⟨hs,hw⟩ := hw n
  exact ⟨⟨hw.valid,hw.common,hw.net⟩,hs,fun _ hx => ⟨upper hw hr hx,lower hw hr⟩⟩

end Cross

end Attainable
end
