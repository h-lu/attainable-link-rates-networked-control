module

public import RateReview.Proofs.Scroll.Book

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

def Queue (B : Book A) (j : ℕ) (f : ℕ → Button A)
    (i : ℕ) (l : List ℕ) (w : List A) (b : Bool) :=
  B.game.state j f i = (j,l,0,w,b)

theorem print_word {l : List ℕ} {w : List A} {b}
    (hf : B.game.Path j f) (hi : B.Queue j f i l w b) :
    (∀ r (hr : r < w.length), f (i+r) = press w[r]) ∧ B.Queue j f (i+w.length) l [] b := by
  induction w generalizing i with
  | nil => exact ⟨fun _ hr => by contradiction,hi⟩
  | cons v w ih =>
    have h' := hf i
    unfold Queue at hi
    rw [hi] at h'
    have hx : f i = press v := by
      change B.allow (f i) _ at h'
      rcases he : f i with (_|(_|(_|x))) <;> simp [he,allow] at h'
      rw [h']
    have hs : B.Queue j f (i+1) l w b := by rw [Queue,Game.state,hx,hi]; rfl
    obtain ⟨hh,hq⟩ := ih hs
    constructor
    · rintro (_|r) hr
      · exact hx
      rw [show i+r.succ = i+1+r by omega]
      exact hh r (by simpa using hr)
    rw [List.length_cons,show i+(w.length+1) = i+1+w.length by omega]
    exact hq

theorem on_hold {l : List ℕ} (hf : B.game.Path j f) (hi : B.Queue j f i l [] true) :
    ∀ t, i ≤ t → f t = stop := by
  have hs t (ht : i ≤ t) : B.Queue j f t l [] true ∧ f t = stop := by
    induction t,ht using Nat.le_induction with
    | base =>
      have h := hf i
      unfold Queue at hi
      rw [hi] at h
      refine ⟨hi,?_⟩
      change B.allow (f i) _ at h
      rcases he : f i with (_|(_|(_|x))) <;> simp [he,allow] at h
      rfl
    | succ t _ ih =>
      have hs := (B.game.final _ _ (hf t)
        (by change decide _ = _; simp [ih.2]) _).mp (hf (t+1))
      refine ⟨?_,hs.symm.trans ih.2⟩
      rw [Queue,Game.state,ih.2]; exact ih.1
  exact fun t h => (hs t h).2

theorem count_more {l : List ℕ} (hi : B.Queue j f i l [] false)
    (hm : ∀ r < m, f (i+r) = more) :
    B.game.state j f (i+m) = ready j l m := by
  induction m with
  | zero => exact hi
  | succ m ih =>
    rw [← Nat.add_assoc,Game.state,ih (fun r hr => hm r (by omega)),hm _ (by omega)]
    rfl

theorem chapter {l : List ℕ} (hf : B.game.Path j f) (hi : B.Queue j f i l [] false)
    (hm : ∀ r < m, f (i+r) = more) (hd : f (i+m) ≠ more) :
    let x : Page := (j,l ++ [m])
    B.accept x ∧ f (i+m) = send ∧
      (∀ r (hr : r < (B.word x).length), f (i+m+1+r) = press (B.word x)[r]) ∧
      B.Queue j f (i+m+1+(B.word x).length) x.2 [] (B.last x) := by
  intro x
  have hs := count_more hi hm
  have hh := hf (i+m)
  rw [hs] at hh
  have he : f (i+m) = send := by
    change B.allow (f (i+m)) _ at hh
    rcases e : f (i+m) with (_|(_|(_|y))) <;>
      first | exact False.elim (hd e) | rfl | simp [e,allow,ready] at hh
  rw [he] at hh
  exact ⟨hh.2,he,print_word (w := B.word x) hf (by
    rw [Queue,Game.state,he,hs]; rfl)⟩

def opening (c a : ℕ → ℕ) (k : ℕ) := c k + a k + 1

/-- Index the requests by their position in the successful part of the path. -/
structure Tale (B : Book A) (j : ℕ) (f : ℕ → Button A)
    (a c : ℕ → ℕ) (E : ℕ → Prop) : Prop where
  zero : c 0 = 0
  next : ∀ k, c (k+1) = opening c a k + (B.word (note j a k)).length
  initial : ∀ k, E (k+1) → E k ∧ B.last (note j a k) = false
  ok : ∀ k, E k → B.accept (note j a k)
  choosing : ∀ k, E k → ∀ i < a k, f (c k+i) = more
  sent : ∀ k, E k → f (c k+a k) = send
  printed : ∀ k, E k → ∀ r (hr : r < (B.word (note j a k)).length),
    f (opening c a k + r) = press (B.word (note j a k))[r]
  stopped : ∀ k, E k → B.last (note j a k) = true → ∀ t, c (k+1) ≤ t → f t = stop
  stalled : ∀ k, (k = 0 ∨ ∃ i, k = i+1 ∧ E i ∧ B.last (note j a i) = false) →
    ¬ E k → ∀ t, c k ≤ t → f t = more

end Book

end Scroll

end Attainable
end
