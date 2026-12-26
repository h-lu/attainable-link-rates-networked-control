module

public import RateReview.Proofs.Score.Trace

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


variable {I X : Type} [Fintype I]

def eval {R : Type} [Semiring R] (w x : I → R) := ∑ i, w i * x i

/-- An integral linear observable of a finite list of features. -/
def Form (V : X → I → ℤ) (f : X → ℤ) :=
  ∃ w : I → ℤ, ∀ x, eval w (V x) = f x

variable {V : X → I → ℤ} {f g : X → ℤ}

theorem coordinate (V : X → I → ℤ) (i : I) : Form V (fun x => V x i) := by
  exact ⟨fun j => if i = j then 1 else 0,fun x => by simp [eval,ite_mul]⟩

theorem Form.add (hf : Form V f) (hg : Form V g) : Form V (fun x => f x + g x) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨fun i => u i + v i,fun x => by
    dsimp only; rw [← hu,← hv]; simp [eval,add_mul,Finset.sum_add_distrib]⟩

theorem Form.sub (hf : Form V f) (hg : Form V g) : Form V (fun x => f x - g x) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨fun i => u i - v i,fun x => by
    dsimp only; rw [← hu,← hv]; simp [eval,sub_mul,Finset.sum_sub_distrib]⟩

theorem Form.scale (hf : Form V f) (c : ℤ) : Form V (fun x => c * f x) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨fun i => c * u i,fun x => by dsimp only; rw [← hu]; simp [eval,mul_assoc,Finset.mul_sum]⟩

theorem Form.of_eq (hf : Form V f) (h : ∀ x, f x = g x) : Form V g := funext h ▸ hf

theorem form_zero (V : X → I → ℤ) : Form V (fun _ => 0) :=
  ⟨fun _ => 0,fun _ => by simp [eval]⟩

theorem Form.constant (h : Form V (fun _ => 1)) (c : ℤ) : Form V (fun _ => c) :=
  (h.scale c).of_eq fun _ => mul_one c

/-- Homogeneous degree-two part together with accumulated error. -/
def quad (V : X → I → ℤ) (e : X → ℤ) (x : X) : Option (I × I) → ℤ
  | some (i,j) => V x i * V x j
  | none => e x

variable {e : X → ℤ}

theorem Form.times (hf : Form V f) (hg : Form V g) :
    Form (quad V e) (fun x => f x * g x) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  refine ⟨fun a => a.elim 0 (fun p => u p.1 * v p.2),fun x => ?_⟩
  dsimp only; rw [← hu,← hv,eval,eval,eval,Fintype.sum_option,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Option.elim_none,zero_mul,zero_add,Option.elim_some,quad]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Form.lift (hf : Form V f) (h : Form V (fun _ => 1)) : Form (quad V e) f :=
  (hf.times h).of_eq fun _ => mul_one _

theorem Form.square (hf : Form V f) : Form (quad V e) (fun x => f x ^ 2) :=
  (hf.times hf).of_eq fun _ => (sq _).symm

theorem error_form (V : X → I → ℤ) (e : X → ℤ) : Form (quad V e) e :=
  coordinate _ none

end Score

end Attainable
end
