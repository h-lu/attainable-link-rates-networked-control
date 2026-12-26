module

public import RateReview.Proofs.Score.Machine
public import RateReview.Proofs.Design.Hull

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


open QE Design

def CodedRat {X : Type} [Primcodable X] (f : X → ℚ) :=
  ∃ a : X → Fraction, Primrec a ∧ ∀ x, rat (a x) = f x

variable {I A X : Type} [Primcodable X] {b : ℚ}

theorem coded_const (q : ℚ) : CodedRat (fun _ : X => q) := by
  obtain ⟨a,rfl⟩ := rat_fraction q
  exact ⟨_,.const a,fun _ => rfl⟩

theorem CodedRat.mul {f g : X → ℚ} (h : CodedRat f) (h' : CodedRat g) :
    CodedRat (fun x => f x * g x) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  exact ⟨_,pr_mulF.comp (hu.pair hv),fun x => (rat_mulF _ _).trans (by rw [he,he'])⟩

theorem CodedRat.add {f g : X → ℚ} (h : CodedRat f) (h' : CodedRat g) :
    CodedRat (fun x => f x + g x) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  exact ⟨_,pr_addF.comp (hu.pair hv),fun x => (rat_addF _ _).trans (by rw [he,he'])⟩

theorem CodedRat.total [Fintype I] {f : I → X → ℚ} (h : ∀ i, CodedRat (f i)) :
    CodedRat (fun x => ∑ i, f i x) := by
  suffices ∀ s : Finset I, CodedRat (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (coded_const (X := X) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem CodedRat.expr {f : ℕ → ℚ} (h : CodedRat f) {Y : Type} {k : ℕ} {args : Y → List ℝ} :
    Expr k args (fun n _ => (f n : ℝ)) := by
  obtain ⟨u,hu,he⟩ := h
  exact (expr_fraction hu).eq fun n _ => by rw [he]

variable [Fintype I]

theorem linear_coded (M : Mat I ℚ) (V : I → ℚ)
    (f : ℕ → I → ℚ) (h₀ : f 0 = V) (hs : ∀ n, f (n+1) = applyMat M (f n)) :
    ∀ i, CodedRat (fun n => f n i) := by
  let J := Fin (Fintype.card I)
  let e := Fintype.equivFin I
  choose v hv using (fun i => rat_fraction (V i))
  let step (j : J) (x : J → Fraction) := ∑ i, M (e.symm j) i * rat (x (e i))
  have hc (j : J) : CodedRat (step j) := by
    unfold step
    apply CodedRat.total
    intro i
    exact (coded_const _).mul ⟨_,Primrec.fin_app.comp .id (.const (e i)),fun _ => rfl⟩
  unfold CodedRat at hc
  choose g hg he using hc
  let G (x : J → Fraction) (j : J) := g j x
  have hG : Primrec G :=
    Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := g)).mpr hg).swap
  let u (n : ℕ) := Nat.rec (motive := fun _ => J → Fraction)
    (fun j => v (e.symm j)) (fun _ t => G t) n
  have hu : Primrec u :=
    Primrec.nat_rec' (h := fun _ z => G z.2) .id (.const _) (hG.comp (.comp .snd .snd))
  have h (n : ℕ) (i : I) : rat (u n (e i)) = f n i := by
    induction n generalizing i with
    | zero =>
      change rat (v (e.symm (e i))) = _
      rw [Equiv.symm_apply_apply,hv,h₀]
    | succ n ih =>
      change rat (g (e i) (u n)) = _
      rw [he,hs]
      simp only [step,Equiv.symm_apply_apply,ih,applyMat,eval]
  exact fun i => ⟨_,Primrec.fin_app.comp hu (.const (e i)),fun n => h n i⟩

namespace Machine

variable (D : Machine I A b)

def initialQ (n : ℕ) := feed D.M D.V (List.replicate n none)

theorem initialQ_succ (n) : D.initialQ (n+1) = applyMat (D.M none) (D.initialQ n) := by
  rw [initialQ,List.replicate_succ',feed_append]
  rfl

theorem initial_coded (i : I) : CodedRat (fun n => D.initialQ n i) :=
  linear_coded _ _ _ rfl D.initialQ_succ i

end Machine

end Score

end Attainable
end
