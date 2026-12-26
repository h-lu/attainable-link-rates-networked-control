module

public import RateReview.Proofs.Borel.Frames

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

theorem least {P : α → ℕ → Prop} {m : α → ℕ}
    (hp : ∀ i, MeasurableSet {x | P x i})
    (h : ∀ x, P x (m x)) (hl : ∀ x i, i < m x → ¬P x i) : Read m := by
  let he := fun x => (show ∃ i, P x i from ⟨_,h x⟩)
  let n := fun x => Nat.find (he x)
  have hn : Read n :=
    read (Measurable.find (f := fun i _ => i) (p := fun i x => P x i)
      (fun _ => measurable_const) hp he)
  have heq : m = n := funext fun x =>
    le_antisymm (le_of_not_gt fun hi => hl x _ hi (Nat.find_spec (he x))) (Nat.find_min' _ (h x))
  exact heq.symm ▸ hn

variable {A : Type} {e : α → ℕ → Event A}
    {j : α → ℕ} {p : α → ℕ → ℕ} {w : α → ℕ → A}

theorem marked [Nonempty A] (he : Reads e) (ht : ∀ x, Timing (e x) (2*j x) (w x) (p x)) :
    Read j ∧ Reads w := by
  have hj : Read (fun x => 2*j x) := by
    apply least (P := fun x i => e x i = .start) (fun i => (he i).test (· = .start))
      (fun x => (ht x).start)
    intro x i hi
    rw [(ht x).load i hi]
    simp
  have hp : Reads p := by
    intro n
    induction n with
    | zero =>
      apply least (P := fun x i => 2*j x+1 ≤ i ∧ e x i ≠ .wait)
        (fun i => (hj.pair (he i)).test (fun z => z.1+1 ≤ i ∧ z.2 ≠ .wait))
      · exact fun x => ⟨(ht x).le 0,by rw [(ht x).atTime]; simp⟩
      exact fun x i hi h => h.2 ((ht x).wait 0 _ h.1 hi)
    | succ n ih =>
      apply least (P := fun x i => p x n+1 ≤ i ∧ e x i ≠ .wait)
        (fun i => (ih.pair (he i)).test (fun z => z.1+1 ≤ i ∧ z.2 ≠ .wait))
      · exact fun x => ⟨(ht x).le (n+1),by rw [(ht x).atTime]; simp⟩
      exact fun x i hi h => h.2 ((ht x).wait (n+1) _ h.1 hi)
  constructor
  · simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hj.map (· / 2)
  intro n
  let extract : Event A → A
    | .mark a => a
    | _ => Classical.arbitrary A
  have hh : (fun x => w x n) = fun x => extract (e x (p x n)) :=
    funext fun x => by rw [(ht x).atTime]
  rw [hh]
  exact (he.get (hp n)).map extract

open Book
variable [Primcodable Y] [Fintype Y] {R : Scroll.Plan Y} {b : α → ℕ → Event (Scroll.Key Y)}

theorem pages (hb : Reads b) (W : ∀ x, Run R (b x)) (hi : ∀ x k, (W x).E k) :
    Read (fun x => (W x).j) ∧ Reads (fun x => (W x).a) := by
  obtain ⟨hj,hf⟩ := marked hb (fun x => (W x).time)
  refine ⟨hj,Reads.of_initial ?_⟩
  have hh (k) : Read (fun x => (W x).c k) ∧ Read (fun x => initial (W x).a k) := by
    induction k with
    | zero =>
      simp only [fun x => (W x).tale.zero]
      exact ⟨Read.const _,Read.const []⟩
    | succ k ih =>
      have ha : Read (fun x => (W x).a k) := by
        apply least (P := fun x i => (W x).f ((W x).c k + i) = send)
          (fun i => (hf.get (ih.1.map (· + i))).test (· = send))
          (fun x => (W x).tale.sent _ (hi x _))
        intro x i h
        rw [(W x).tale.choosing _ (hi x _) _ h]; simp [more,send]
      have hpre : Read (fun x => initial (W x).a (k+1)) := by
        simp only [initial_succ]
        exact (ih.2.pair ha).map fun z => z.1++[z.2]
      refine ⟨?_,hpre⟩
      simp only [fun x => (W x).tale.next k]
      exact ((ih.1.pair ha).pair (hj.pair hpre)).map fun z =>
        z.1.1 + z.1.2 + 1 + (R.book.word z.2).length
  exact fun k => (hh k).2

end Borel

end Attainable
end
