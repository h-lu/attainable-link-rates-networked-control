module

public import RateReview.Proofs.Scroll.Policy

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {A : Type} [Primcodable A]

namespace Book

variable {B : Book A} {j i k m : ℕ} {f : ℕ → Button A} {a c : ℕ → ℕ}

theorem picked {l : List ℕ} (hf : ∀ i, f i = pick a (B.game.state j f i))
    (hi : B.Queue j f i l [] false) :
    (∀ m < a l.length, f (i+m) = more) ∧ f (i+a l.length) = send := by
  have hx : ∀ m < a l.length, f (i+m) = more := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rw [hf,count_more hi (fun r hr => ih r hr (hr.trans hm))]
      simp [pick,hm.ne]
  refine ⟨hx,?_⟩
  rw [hf,count_more hi hx]
  simp [pick]

def start (B : Book A) (j : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => start B j a k + a k + 1 + (B.word (note j a k)).length

theorem start_succ (B : Book A) (j a k) :
    B.start j a (k+1) = opening (B.start j a) a k + (B.word (note j a k)).length := by
  rw [start]; rfl

theorem ready_after (hf : ∀ i, f i = pick a (B.game.state j f i))
    (hp : B.game.Path j f) (hi : B.Queue j f i (initial a k) [] false) :
    (∀ m < a k, f (i+m) = more) ∧ f (i+a k) = send ∧
    (∀ r (hr : r < (B.word (note j a k)).length),
      f (i+a k+1+r) = press (B.word (note j a k))[r]) ∧
    B.Queue j f (i+a k+1+(B.word (note j a k)).length)
      (initial a (k+1)) [] (B.last (note j a k)) := by
  have hh := picked hf hi
  rw [length_initial] at hh
  have ht := chapter hp hi hh.1 (by rw [hh.2]; simp [send,more])
  have he : (j,initial a k ++ [a k]) = note j a k := by rw [note,initial_succ]
  dsimp only at ht
  rw [he] at ht
  rw [initial_succ]
  exact ⟨hh.1,ht.2⟩

theorem produce [Finite A] (ha : B.proper j a) :
    ∃ f c, B.game.Path j f ∧ B.Tale j f a c (B.openAt j a) ∧
      (Computable a → Regular f) := by
  obtain ⟨f,hf,hc⟩ := policy B j a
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
    fun k h => (ready_after hf hp (hw k h)).2.2.1,?_,?_⟩,hc inferInstance⟩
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

end Book

end Scroll

end Attainable
end
