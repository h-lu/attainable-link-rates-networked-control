module

public import RateReview.Proofs.Storage.Column
public import RateReview.Proofs.Dial.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score


/- A finite family of integer equalities can be checked with a nonnegative
quadratic cost. All the terms use the same list of features. -/
variable {X I A : Type} [Fintype I] {V : X → I → ℤ}
  {P Q : X → Prop} {u v : X → ℤ}


abbrev Lift (V : X → I → ℤ) (x : X × ℤ) := V x.1

def Quads (V : X → I → ℤ) (u : X → ℤ) :=
  Form (quad (Lift V) Prod.snd) (fun x => u x.1)

def Guarded (V : X → I → ℤ) (P : X → Prop) :=
  ∃ u, Quads V u ∧ (∀ x, 0 ≤ u x) ∧ ∀ x, u x = 0 ↔ P x

theorem linear (h : Form V u) : Form (Lift V) (fun x => u x.1) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,fun x => hw x.1⟩

namespace Guarded

theorem equal (hu : Form V u) (hv : Form V v) : Guarded V (fun x => u x = v x) :=
  ⟨fun x => (u x-v x)^2,(linear (hu.sub hv)).square,fun x => sq_nonneg _,fun x =>
    by simp [sub_eq_zero]⟩

theorem all (V : X → I → ℤ) : Guarded V (fun _ => True) :=
  ⟨fun _ => 0,form_zero _,fun _ => le_rfl,by simp⟩

theorem replace (h : Guarded V P) (he : ∀ x, P x ↔ Q x) : Guarded V Q :=
  (funext (fun x => propext (he x))) ▸ h

theorem and (h : Guarded V P) (g : Guarded V Q) : Guarded V (fun x => P x ∧ Q x) := by
  obtain ⟨u,hu,hn,he⟩ := h
  obtain ⟨v,hv,hv',hf⟩ := g
  refine ⟨fun x => u x + v x,Form.add hu hv,fun x => add_nonneg (hn x) (hv' x),fun x => ?_⟩
  dsimp only
  rw [← he,← hf]
  have := hn x
  have := hv' x
  omega

theorem every {J : Type} [Fintype J] {p : J → X → Prop} (h : ∀ j, Guarded V (p j)) :
    Guarded V (fun x => ∀ j, p j x) := by
  suffices ∀ s : Finset J, Guarded V (fun x => ∀ j ∈ s, p j x) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using all V
  | @insert j s _ ih => simpa using (h j).and ih

end Guarded

/-- A finite alphabet acts on states. A finite list of observables closes
under each command, and the legality tests are finite systems of equations. -/
structure Reader (X A I : Type) [Fintype I] where
  start : ℕ → X
  load : X → X
  push : A → X → X
  allow : A → X → Prop
  done : X → Prop
  feature : X → I → ℤ
  initial : ∀ n, load (start n) = start (n+1)
  unit : Form feature (fun _ => 1)
  builds : ∀ i, Form feature (fun x => feature (load x) i)
  acts : ∀ a i, Form feature (fun x => feature (push a x) i)
  legal : ∀ a, Guarded feature (allow a)
  endTest : Guarded feature done

namespace Reader
variable (C : Reader X A I)

inductive Walk : X → X → ℕ → Prop
  | refl (x) : Walk x x 0
  | add {x y t} (a : A) : Walk x y t → C.allow a y → Walk x (C.push a y) (t+1)

theorem Walk.trans {C : Reader X A I} {x y z t u}
    (h : C.Walk x y t) (g : C.Walk y z u) : C.Walk x z (t+u) := by
  induction g with
  | refl => exact h
  | add a _ ha ih => exact .add a ih ha

def Solves (n t : ℕ) := ∃ y, C.Walk (C.start n) y t ∧ C.done y

end Reader

end Speed

end Attainable
end
