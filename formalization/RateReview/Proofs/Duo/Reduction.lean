module

public import RateReview.Proofs.Duo.Budget

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Duo
open Effective Grid Wire Design Signal Rhythm

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] {p : Plant} {s : Protocol p}
    {j : Bool → Link g} {i : Fin 2} {e : Link g} {t l m n a b : ℕ} {X : Kind}
    {f : Tape 2} {B : Amount} {S A : Type} {E : Screen S} {R : Law S A E}
    {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop} {shape : Plant → Prop}

open Transfer

def Realizes (j : Bool → Link g) (shape : Plant → Prop) :=
  ∀ {S A : Type} [Fintype A] [Nonempty A] {E : Screen S} {R : Law S A E}
    {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}, Queue.Represents T R out →
      ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, OnGraph g (p n) ∧ shape (p n) ∧
        ∀ X, X ≠ .S →
          (Ternary.Samples T X n → budget j (p n) ∈ region (p n) .reserve X) ∧
          (budget j (p n) ∈ region (p n) .reserve X → Ternary.Branch T n)

theorem hard (hr : Realizes j shape) {V : ℕ → Prop}
    (hx : X ≠ .S) (ht : Ternary.Encodes T X V)
    (hh : ∀ Y, ordinaryLevel .reserve X Y → Contest.Reduces Y V) :
    Hard (ordinaryLevel .reserve X) (fun n => OnGraph g (readPlant n))
      (fun n => budget j (readPlant n) ∈ region (readPlant n) .reserve X)
      (fun n => shape (readPlant n)) := by
  obtain ⟨D⟩ := (Queue.game ht.1).mission.solvable
  let : Nonempty (Queue.Command D) := ⟨Queue.send D (fun _ => none) 0⟩
  obtain ⟨p,hp,he⟩ := hr (Queue.represents ht.1 D)
  intro Y hy
  obtain ⟨f,hf,hf'⟩ := hh Y hy
  refine ⟨fun i => Encodable.encode (p (f i)),(Primrec.encode.comp (hp.comp hf)).to_comp,fun i => ?_⟩
  dsimp only
  rw [read_encode,hf']
  obtain ⟨hg,hs,h⟩ := he (f i)
  obtain ⟨hu,hl⟩ := h X hx
  refine ⟨hg,hs,fun h => ?_,fun h => ht.2.1 _ (hl h)⟩
  obtain ⟨z⟩ := ht.2.2 _ h
  exact hu z

theorem fixed (hr : Realizes j shape) (hs : Single.Available shape)
    (hg : GraphOK g) (hne : g.links ≠ []) (hnd : g.links.Nodup) :
    FixedHard g shape (ordinaryLevel .reserve) (pairPrice (j false).val (j true).val) := by
  intro X
  cases X with
  | A => exact hard hr (by simp) Ternary.analytic (fun _ h => Index.analytic h)
  | D => exact hard hr (by simp) Ternary.third_level (fun _ h => Contest.third h)
  | C => exact hard hr (by simp) Ternary.fourth_level (fun _ h => Index.fourth h)
  | S => exact Single.pair_finite hs hg hne hnd _ _

end Duo

end Attainable
end
