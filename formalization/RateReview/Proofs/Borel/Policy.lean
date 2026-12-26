module

public import RateReview.Proofs.Borel.Decode

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}

open Scroll.Book

variable {A : Type} [Primcodable A] {B : Book A} {j : ℕ}

theorem policy_tale {a : ℕ → ℕ} (ha : B.proper j a) :
    ∃ f c, B.game.Path j f ∧ B.Tale j f a c (B.openAt j a) ∧
      (∀ i, f i = pick a (B.game.state j f i)) := by
  obtain ⟨f,hf,_⟩ := policy B j a
  have hp := follows hf ha
  let c := B.start j a
  have hw k (hk : B.openAt j a k) : B.Queue j f (c k) (initial a k) [] false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh := (ready_after hf hp (ih (fun i hi => hk _ (by omega)))).2.2.2
      rw [hk k (by omega)] at hh
      rw [show c _ = _ from B.start_succ j a k]
      exact hh
  refine ⟨f,c,hp,⟨rfl,B.start_succ j a,fun k h => ⟨fun i hi => h _ (by omega),h _ (by omega)⟩,
    ha,fun k h => (ready_after hf hp (hw k h)).1,fun k h => (ready_after hf hp (hw k h)).2.1,
    fun k h => (ready_after hf hp (hw k h)).2.2.1,?_,?_⟩,hf⟩
  · intro k h he
    have hh := (ready_after hf hp (hw k h)).2.2.2
    rw [he] at hh
    rw [show c _ = _ from B.start_succ j a k]
    exact on_hold hp hh
  intro k hk hn
  exfalso; apply hn
  rcases hk with rfl|⟨l,rfl,h₁,h₂⟩
  · intro i hi; omega
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi
  · exact h₂
  exact h₁ _ hi

theorem buttons {a : α → ℕ → ℕ} (ha : Reads a) (hp : ∀ x, B.proper j (a x)) :
    ∃ f, Reads f ∧ ∀ x, B.game.Path j (f x) ∧
      ∃ c, B.Tale j (f x) (a x) c (B.openAt j (a x)) := by
  choose f c hf hc h using fun x => policy_tale (hp x)
  have pick_at (i) (hs : Read (fun x => B.game.state j (f x) i)) :
      Read (fun x => f x i) := by
    simp only [fun x => h x i]
    apply hs.bind (a := fun s x => pick (a x) s)
    intro s
    exact (ha s.2.1.length).map fun n => pick (fun _ => n) s
  refine ⟨f,fun i => pick_at i ?_,fun x => ⟨hf x,_,hc x⟩⟩
  induction i with
  | zero => exact Read.const _
  | succ i ih =>
    simp only [Script.Game.state]
    exact ((pick_at i ih).pair ih).map fun z => B.game.act z.1 z.2

end Borel

end Attainable
end
