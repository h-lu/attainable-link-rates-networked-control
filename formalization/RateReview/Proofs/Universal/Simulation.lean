module

public import RateReview.Proofs.Universal.Check

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Universal
open Effective Grid

open MeasureTheory PolishSpace
open scoped Topology

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ}

abbrev Tree := List ℕ → Prop
abbrev Rel := List ℕ → List ℕ → Prop

def branch (T : Tree) := ∃ y, ∀ n, T (initial y n)

/-- At a live node every label may be played. A dead node has no moves. -/
def simulates (T U : Tree) (R : Rel) :=
  ∀ p q, R p q → T p → U q ∧ ∀ i : ℕ, ∃ j, R (p++[i]) (q++[j])

def can (T U : Tree) (p q : List ℕ) :=
  ∃ R, simulates T U R ∧ R p q

def result (T U : Tree) := can T U [] []

variable {T U : Tree} {p q : List ℕ} {R : Rel}

theorem propagate : simulates T U (can T U) := by
  rintro p q ⟨R,hR,hpq⟩ hp
  obtain ⟨hq,hs⟩ := hR _ _ hpq hp
  refine ⟨hq,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hs i
  exact ⟨j,R,hR,hj⟩

theorem step (h : T p → U q ∧ ∀ i, ∃ j, can T U (p++[i]) (q++[j])) : can T U p q := by
  refine ⟨fun x y => can T U x y ∨ (x = p ∧ y = q),?_,.inr ⟨rfl,rfl⟩⟩
  intro x y hxy hx
  have hh : U y ∧ ∀ i, ∃ j, can T U (x++[i]) (y++[j]) := by
    rcases hxy with ha|⟨rfl,rfl⟩
    · exact propagate _ _ ha hx
    exact h hx
  obtain ⟨hy,hh⟩ := hh
  exact ⟨hy,fun i => (hh i).imp (fun _ h' => Or.inl h')⟩

theorem total (T U : Tree) : result T U ∨ result U T := by
  by_cases h : can T U [] []
  · exact .inl h
  refine .inr ⟨fun q p => ¬ can T U p q,?_,h⟩
  intro q p hn hq
  by_contra! hh
  apply hn
  apply step
  intro hp
  exact ⟨hq,fun i => by
    by_contra! h'
    obtain ⟨j,hj⟩ := hh hp
    exact h' j (hj i)⟩

theorem transfers (h : result T U) (ht : branch T) : branch U := by
  obtain ⟨R,hR,h₀⟩ := h
  obtain ⟨x,hx⟩ := ht
  have hh (n q) : ∃ j, R (initial x n) q → R (initial x (n+1)) (q++[j]) := by
    by_cases h : R (initial x n) q
    · obtain ⟨j,hj⟩ := (hR _ _ h (hx n)).2 (x n)
      exact ⟨j,fun _ => by rw [initial_succ]; exact hj⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using hh
  let l : ℕ → List ℕ := Nat.rec [] fun i q => q ++ [f i q]
  let y n := f n (l n)
  have he (n) : initial y n = l n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [initial_succ,ih]
  have hr (n) : R (initial x n) (l n) := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact hf n (l n) ih
  exact ⟨y,fun n => (he n).symm ▸ (hR _ _ (hr n) (hx n)).1⟩

end Universal

end Attainable
end
