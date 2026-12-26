module

public import RateReview.Proofs.Independent.Compression

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Transfer
open Effective


def Stable (L : Level) :=
  ∀ {P Q : ℕ → Prop} {f : ℕ → ℕ}, L P → ComputablePred Q → Computable f →
    L (fun i => Q i ∧ P (f i))

theorem stable_Sigma1 : Stable Sigma1 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,exists_and_left]

theorem stable_Pi1 : Stable Pi1 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,forall_and,forall_const]

theorem stable_Sigma2 : Stable Sigma2 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,forall_and,forall_const,exists_and_left]

theorem stable_Pi2 : Stable Pi2 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,forall_and,forall_const,exists_and_left]

theorem stable_Sigma3 : Stable Sigma3 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,forall_and,forall_const,exists_and_left]

theorem stable_Sigma4 : Stable Sigma4 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,forall_and,forall_const,exists_and_left]

theorem stable_Sigma11 : Stable Sigma11 := by
  rintro P Q f ⟨T,hT,he⟩ hQ hf
  refine ⟨fun z => Q z.1 ∧ T (f z.1,z.2),
    conjunction (preimage hQ .fst) (preimage hT ((hf.comp .fst).pair .snd)),?_⟩
  intro i
  simp only [he,forall_and,forall_const,exists_and_left]

theorem stable_ordinary (τ : Row) (X : Kind) : Stable (ordinaryLevel τ X) := by
  cases τ <;> cases X <;> first
   | exact stable_Sigma1
   | exact stable_Sigma2
   | exact stable_Sigma3
   | exact stable_Sigma4
   | exact stable_Sigma11

theorem stable_burst (b : Excess) (τ : Row) (X : Kind) : Stable (burstLevel b τ X) := by
  cases b <;> cases τ <;> cases X <;> first
   | exact stable_Sigma1
   | exact stable_Pi1
   | exact stable_Sigma2
   | exact stable_Sigma3

variable {L : Level} {P Q V : ℕ → Prop} {f : ℕ → ℕ}

theorem Stable.reduce (h : Stable L) (hp : L P) (hv : ComputablePred V) (hf : Computable f)
    (he : ∀ n, V n → (Q n ↔ P (f n))) : L (fun i => V i ∧ Q i) := by
  have h' : (fun i => V i ∧ Q i) = (fun i => V i ∧ P (f i)) :=
    funext fun n => propext (and_congr_right (he n))
  rw [h']
  exact h hp hv hf

/-- The input to any reduction must be valid also on no instances. -/
def Hard (L : Level) (V Y Z : ℕ → Prop) :=
  ∀ P, L P → ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, V (f n) ∧ Z (f n) ∧ (P n ↔ Y (f n))

theorem Hard.compose {V' Y Y' Z Z' : ℕ → Prop}
    (h : Hard L V Y Z) (hf : Computable f)
    (he : ∀ i, V i → Z i → V' (f i) ∧ Z' (f i) ∧ (Y i ↔ Y' (f i))) :
    Hard L V' Y' Z' := by
  intro P hp
  obtain ⟨g,hg,h'⟩ := h P hp
  refine ⟨fun n => f (g n),hf.comp hg,fun n => ?_⟩
  obtain ⟨hv,hz,hp⟩ := h' n
  obtain ⟨hv',hz',hy⟩ := he _ hv hz
  exact ⟨hv',hz',hp.trans hy⟩

end Transfer

end Attainable
end
