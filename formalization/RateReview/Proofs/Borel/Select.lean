module

public import RateReview.Proofs.Borel.Discrete

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

theorem step [Countable X] [Nonempty X] {Q : α → X → Prop}
    (hm : ∀ a, MeasurableSet {x | Q x a}) :
    ∃ f, Read f ∧ ∀ x, (∃ a, Q x a) → Q x (f x) := by
  obtain ⟨e,he⟩ := exists_surjective_nat X
  obtain ⟨m,hread,hprop⟩ := search (P := fun x n => (∃ a, Q x a) → Q x (e n))
    (fun n => by
      simp only [imp_iff_not_or]
      exact (exists_set hm).compl.union (hm _)) (by
      intro x
      by_cases h : ∃ a, Q x a
      · obtain ⟨a,ha⟩ := h
        obtain ⟨n,rfl⟩ := he a
        exact ⟨n,fun _ => ha⟩
      exact ⟨0,fun hh => (h hh).elim⟩)
  exact ⟨_,hread.map e,hprop⟩

/-- Choose successively along a measurable family of pruned trees. -/
theorem path [Countable X] [Nonempty X] {P : α → List X → Prop}
    (hm : ∀ l, MeasurableSet {x | P x l})
    (h0 : ∀ x, P x [])
    (hs : ∀ x l, P x l → ∃ a, P x (l++[a])) :
    ∃ u, Reads u ∧ ∀ x n, P x (initial (u x) n) := by
  choose next hn hp using fun l : List X =>
    step (Q := fun x a => P x (l++[a])) (fun _ => hm _)
  let pre := fun (x : α) (n : ℕ) =>
    Nat.rec (motive := fun _ => List X) [] (fun _ l => l++[next l x]) n
  have hr : ∀ n, Read (fun x => pre x n) := by
    intro n
    induction n with
    | zero => exact Read.const []
    | succ n ih => exact (ih.pair (ih.bind hn)).map fun z => z.1++[z.2]
  let w := fun x n => next (pre x n) x
  have he : ∀ x n, initial (w x) n = pre x n := by
    intro x n
    induction n with
    | zero => rfl
    | succ n ih => rw [initial_succ,ih]
  refine ⟨w,fun n => (hr n).bind hn,fun x n => ?_⟩
  rw [he]
  induction n with
  | zero => exact h0 x
  | succ n ih => exact hp _ x (hs _ _ ih)

theorem Reads.measurable [MeasurableSpace X] (h : Reads u) : Measurable u :=
  measurable_pi_iff.mpr fun n => (h n).measurable

theorem Reads.of_measurable [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (h : Measurable u) : Reads u :=
  fun n => read ((measurable_pi_apply n).comp h)

theorem Reads.of_initial {a : α → ℕ → X}
    (h : ∀ n, Read fun x => initial (a x) n) : Reads a := by
  intro n
  by_cases hα : Nonempty α
  · let e := a (Classical.choice hα) n
    simpa only [getD_initial (Nat.lt_succ_self n)] using
      (h (n+1)).map (fun l => l.getD n e)
  have : IsEmpty α := not_nonempty_iff.mp hα
  refine ⟨(show range (fun x => a x n) = ∅ by ext; simp).symm ▸ ?_,?_⟩
  · exact countable_empty
  · intro P; convert MeasurableSet.empty

end Borel

end Attainable
end
