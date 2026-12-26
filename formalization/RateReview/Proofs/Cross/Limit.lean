module

public import RateReview.Proofs.Cross.Rows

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

variable {d h : ℕ} {u : ℕ → Bill}

open Rhythm

def Audited (F : Pair g) (w : Channel g K U 2 p) (s : Protocol p) (z : Time)
    (D : Law S A E) (out : A → Token.Symbol) :=
  ∀ d N, Rows z d N → (∀ t, d ≤ t → t < d+4*N → Cheap F w s z t) →
    ∃ v, D.Through v N ∧ ∀ i < N, out (v i) = word z d i

theorem extract [Finite A] (hr : Queue.Represents T D out)
    (ha : Attains p .reserve X s (Duo.budget F.port p))
    (hv : Frame.Valid z) (he : Frame.Emits z u) (h : Covers F w s z)
    (ht : Audited F w s z D out) (hx : Token.Exact n (Token.marks id u))
    {B} (hc : Cap (Token.bill (Token.marks id u)) Token.half B) : Ternary.Branch T n := by
  have hi (N : ℕ) : ∃ v, D.Through v N ∧ ∃ a,
      ∀ i < N, Token.marks id u (a+i) = out (v i) := by
    obtain ⟨d,hd,h'⟩ := stretch hv ha h (N+1)
    obtain ⟨v,hv',ho⟩ := ht d _ hd h'
    exact ⟨v,fun i hi => hv' i (by omega),_,fun i hi =>
      (hd.logical hv he i hi).trans (ho i (by omega)).symm⟩
  choose v hp ho using hi
  obtain ⟨f,hf⟩ := Offer.recurrent v
  have hf' : D.Plays f := by
    intro i
    obtain ⟨m,hm,he⟩ := frequently_atTop.mp (hf (i+1)) (i+1)
    rw [← Law.state_congr (D := D) (u := v m) (fun j hj => he j (by omega)),← he i (by omega)]
    exact hp m i hm
  have hh : Queue.Occurs (Token.marks id u) (out ∘ f) := by
    intro N
    obtain ⟨m,hm,he⟩ := frequently_atTop.mp (hf N) N
    obtain ⟨a,ha⟩ := ho m
    exact ⟨a,fun i hi => (ha i (hi.trans_le hm)).trans (congrArg out (he i hi))⟩
  exact Queue.path_of (hr.valid _ hf') (hh.exact hx) (hh.cap hc)

theorem charged (ha : Attains p .reserve X s (Duo.budget F.port p))
    (hv : Frame.Valid z) (h : Covers F w s z) : Frame.Live z ∧
      ∃ u B, Frame.Emits z u ∧ Cap (Token.bill (Token.marks id u)) Token.half B := by
  apply Queue.low (C := clk) rfl space hv (X := X)
  apply Duo.window_price w ha
  intro i t
  have hh := h t (F.port (Duo.side i))
  rw [price,due,Duo.ix_side] at hh
  rw [charge,← Realize.bits]
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (Realize.bound _ _).1)
    (Nat.cast_le.mpr hh)

end Cross

end Attainable
end
