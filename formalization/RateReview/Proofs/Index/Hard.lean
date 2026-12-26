module

public import RateReview.Proofs.Index.Section

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}

open Gauge Universal
variable {p : Plant} {C : Frame.Clock} {F : Merge.Join squareNet}

namespace Represents

theorem reduce {V : ℕ → Prop}
    (h : Contest.Reduces L V) (i : ℕ)
    (hs : ∀ n, V n ↔ real (Nat.pair i n) ∈ sectionSet p τ X) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, parameter (f n) ∈ segment ∧ True ∧
      (L n ↔ parameter (f n) ∈ sectionSet p τ X) := by
  obtain ⟨g,hg,he⟩ := h
  have hf : Primrec fun n => Encodable.encode (number (Nat.pair i (g n))) := by fun_prop
  refine ⟨_,hf.to_comp,fun n => ?_⟩
  simp only [parameter,Denumerable.ofNat_encode]
  exact ⟨small _,trivial,(he n).trans (hs _)⟩

variable (W : Represents N b p)
include W

theorem hard (hb : τ = .base → b=true) : HardLine p τ := by
  intro X
  refine ⟨Transfer.line_upper W.valid τ X,fun Z h => ?_⟩
  cases X with
  | A =>
    apply reduce (analytic h) 0
    intro n
    refine ⟨fun hh => W.gives (analytic_high _ _ hh),fun hh => ?_⟩
    obtain ⟨_,_,hx⟩ := W.tagged hh
    exact analytic_low hx
  | C =>
    apply reduce (fourth h) 1
    intro n
    refine ⟨fun hh => W.gives (fourth_high _ _ hh),fun hh => ?_⟩
    obtain ⟨_,_,hx⟩ := W.tagged hh
    exact fourth_low hx
  | D =>
    apply reduce (Contest.third h) 2
    intro n
    refine ⟨fun hh => W.gives (third_high _ _ hh),fun hh => ?_⟩
    obtain ⟨_,_,hx⟩ := W.tagged hh
    exact third_low hx
  | S =>
    cases τ with
    | base =>
      obtain rfl := hb rfl
      apply reduce (Contest.second h) 4
      intro n
      refine ⟨fun hh => W.gives (second_high _ hh),fun hh => ?_⟩
      obtain ⟨_,_,hx⟩ := W.tagged hh
      exact second_low hx
    | reserve =>
      apply reduce (Contest.first h) 3
      intro n
      refine ⟨fun hh => W.gives (first_high _ _ hh),fun hh => ?_⟩
      obtain ⟨_,_,hx⟩ := W.tagged hh
      exact first_low hx

end Represents

end Index

end Attainable
end
