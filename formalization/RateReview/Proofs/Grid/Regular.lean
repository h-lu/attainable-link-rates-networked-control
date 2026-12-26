module

public import RateReview.Proofs.Grid.Engine
public import RateReview.Proofs.Slow.Test

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


variable {X Y Z A B : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

@[instance_reducible] def finCode (A : Type) [Fintype A] : Primcodable A :=
  Primcodable.ofEquiv _ (Fintype.equivFin A)

def Regular (f : X → A) := ∀ c : Primcodable A, @Computable X A _ c f

theorem regular [c : Primcodable A] [Finite A] {f : X → A} (h : Computable f) : Regular f := by
  intro h'
  exact @Computable.comp X A A _ c h' id f
    (@Primrec.to_comp A A c h' id (@Primrec.dom_finite A A c h' inferInstance id)) h

theorem Regular.code [Primcodable A] {f : X → A} (h : Regular f) : Computable f := h _

theorem Regular.comp {f : X → A} (h : Regular f) {g : Y → X} (hg : Computable g) :
    Regular (fun y => f (g y)) := by
  intro c
  exact (h c).comp hg

theorem Regular.read [Fintype A] {f : X → A} (h : Regular f) (g : A → Y) :
    Computable fun x => g (f x) := by
  let := finCode A
  exact (Primrec.dom_finite g).to_comp.comp h.code

theorem Regular.map [Fintype A] {f : X → A} (h : Regular f) (g : A → B) :
    Regular fun x => g (f x) := by
  intro c
  let _ := c
  exact h.read _

theorem Regular.pair [Fintype A] [Fintype B] {f : X → A} {g : X → B}
    (h : Regular f) (h' : Regular g) : Regular fun x => (f x,g x) := by
  let := finCode A
  let := finCode B
  exact regular (h.code.pair h'.code)

theorem Regular.test [Fintype A] {f : X → A} (h : Regular f) (p : A → Prop) :
    ComputablePred fun x => p (f x) := by
  let := finCode A
  exact preimage (p := p) ⟨inferInstance,(Primrec.dom_finite _).to_comp⟩ h.code

theorem c_cases [Fintype A] {f : X → A} (hf : Regular f)
    {g : A → X → Y} (hg : ∀ a, Computable (g a)) :
    Computable fun x => g (f x) x := by
  by_cases he : Nonempty X
  · obtain ⟨x₀⟩ := he
    suffices h : ∀ s : Finset A, ∃ r, Computable r ∧ ∀ x, f x ∈ s → r x = g (f x) x by
      obtain ⟨r,hr,hr'⟩ := h Finset.univ
      exact hr.of_eq (fun x => hr' x (Finset.mem_univ _))
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_,hg (f x₀),by simp⟩
    | insert a s ha ih =>
      obtain ⟨r,hr,hr'⟩ := ih
      refine ⟨_,c_ite (hf.test (· = a)) (hg a) hr,fun x hx => ?_⟩
      split
      · next h => rw [h]
      next h => exact hr' _ ((Finset.mem_insert.mp hx).resolve_left h)
  · let := not_nonempty_iff.mp he
    exact (Primrec.dom_finite _).to_comp

theorem Regular.cases [Fintype A] {f : X → A} (hf : Regular f)
    {g : A → X → B} (hg : ∀ a, Regular (g a)) :
    Regular fun x => g (f x) x := by
  intro c
  let _ := c
  exact c_cases hf (fun a => (hg a).code)

theorem c_rec {f : ℕ → X} {step : ℕ × X → X} (h : Computable step)
    (he : ∀ i, f (i+1) = step (i,f i)) : Computable f := by
  apply (Computable.nat_rec (h := fun _ p => step p) .id (.const (f 0))
    (h.comp .snd)).of_eq
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [he t]
    exact congrArg (fun x => step (t,x)) ih

theorem c_min {P : X → ℕ → Prop} (h : ComputablePred (fun z : X × ℕ => P z.1 z.2))
    {f : X → ℕ} (hp : ∀ x, P x (f x)) (hl : ∀ x i, i < f x → ¬ P x i) :
    Computable f := by
  let p (x : X) (i : ℕ) := Part.some (decide (P x i))
  have h' : Partrec₂ p := h.decide.partrec
  apply (Partrec.rfind h').of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  exact ⟨by simp [p,hp],fun {i} hi => by simp [p,hl _ i hi]⟩

theorem c_search {P : X → ℕ → Prop} (h : ComputablePred (fun z : X × ℕ => P z.1 z.2))
    (hp : ∀ x, ∃ i, P x i) : ∃ f, Computable f ∧ ∀ x, P x (f x) :=
  ⟨fun x => Nat.find (hp x),c_min h (fun x => Nat.find_spec (hp x))
    (fun x _ hi => Nat.find_min (hp x) hi),fun x => Nat.find_spec (hp x)⟩

end Grid

end Attainable
end
