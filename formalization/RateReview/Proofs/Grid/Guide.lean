module

public import RateReview.Proofs.Grid.Decision

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


namespace Guide

variable {S A Q : Type} {E : Screen S} (D : Law S A E) [Fintype Q]
  (q : Q) (δ : A → Q → Q)

def law : Law (S × Q) (A × Q) (E.prod (Screen.control q)) where
  valid a s := D.valid a.1 s.1 ∧ s.2 = a.2
  apply a s := (D.apply a.1 s.1,δ a.1 s.2)
  tests a := ((D.tests a.1).fst _).and ((Screen.control_test q (fun x => x = a.2)).snd _)
  writes a := (D.writes a.1).prod (Screen.control_write q (fun x => x = a.2) (δ a.1))

def state (u : ℕ → A) : ℕ → Q
  | 0 => q
  | t+1 => δ (u t) (state u t)

def label (u : ℕ → A) (t : ℕ) := (u t,state q δ u t)

theorem joint (u : ℕ → A × Q) (t : ℕ) :
    (law D q δ).state u t =
      (D.state (fun i => (u i).1) t,state q δ (fun i => (u i).1) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Law.state,ih]; rfl

variable {D q δ} {u : ℕ → A}
theorem extract {f : ℕ → A × Q} (h : (law D q δ).Plays f) :
    D.Plays (fun t => (f t).1) ∧ label q δ (fun t => (f t).1) = f := by
  have hi (i) := h i
  simp only [joint] at hi
  exact ⟨fun i => (hi i).1,funext fun i => Prod.ext rfl (hi i).2⟩

theorem plays (q δ) (h : D.Plays u) : (law D (q : Q) δ).Plays (label q δ u) := by
  intro i
  rw [joint]
  exact ⟨h i,rfl⟩

theorem regular [Fintype A] (q : Q) (δ) (h : Regular u) : Regular (label q δ u) := by
  let := finCode A
  let := finCode Q
  have hc : Computable (state q δ u) := c_rec
    (step := fun z => δ (u z.1) z.2)
    ((Primrec.dom_finite (Function.uncurry δ)).to_comp.comp
      ((h.code.comp .fst).pair .snd)) (fun _ => rfl)
  exact h.pair (Grid.regular hc)

theorem periodic (hp : PeriodicTail (fun t => (u t,D.state u t))) {r k}
    (he : ∀ t ≥ k, ∀ x, δ (u t) x = r) :
    PeriodicTail (fun t => (label q δ u t,(law D q δ).state (label q δ u) t)) := by
  obtain ⟨m,d,hd,h⟩ := hp
  have hh (t) (ht : k+1 ≤ t) : state q δ u t = r := by
    cases t with
    | zero => omega
    | succ i => exact he i (by omega) _
  refine ⟨max m (k+1),d,hd,fun i hi => ?_⟩
  simp only [joint,label]
  obtain ⟨hu,hs⟩ := Prod.mk.inj (h i (by omega))
  rw [hu,hs,hh i (by omega),hh (i+d) (by omega)]

end Guide

end Grid

end Attainable
end
