module

public import RateReview.Proofs.Scroll.Chapters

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

def commits (f : ℕ → Button A) (i : ℕ) := ∃ m, f (i+m) ≠ more
def delay (f : ℕ → Button A) (i : ℕ) :=
  if h : commits f i then Nat.find h else 0

omit [Primcodable A] in
theorem delay_spec (h : commits f i) :
    (∀ m < delay f i, f (i+m) = more) ∧ f (i+delay f i) ≠ more := by
  rw [delay,dite_eq_left h]
  exact ⟨fun m hm => not_not.mp (Nat.find_min h hm),Nat.find_spec h⟩

theorem timeline (B : Book A) (j : ℕ) (g : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, c 0 = 0 ∧ ∀ k, c (k+1) =
      opening c (g ∘ c) k + (B.word (note j (g ∘ c) k)).length := by
  let x : ℕ → ℕ × List ℕ := Nat.rec (0,[]) fun _ t =>
    (t.1 + g t.1 + 1 + (B.word (j,t.2 ++ [g t.1])).length,t.2 ++ [g t.1])
  let c (k) := (x k).1
  have he (k) : initial (g ∘ c) k = (x k).2 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [initial_succ,ih]; rfl
  refine ⟨c,rfl,fun k => ?_⟩
  rw [note,he]; rfl

theorem tale (hf : B.game.Path j f) : ∃ a c E, B.Tale j f a c E := by
  obtain ⟨c,h₀,hc⟩ := timeline B j (delay f)
  let a := delay f ∘ c
  let L k := ∀ i < k, commits f (c i) ∧ B.last (note j a i) = false
  let E k := L k ∧ commits f (c k)
  have eqn (k) : note j a k = (j,initial a k ++ [a k]) := by rw [note,initial_succ]
  have hs (k) (h : L k) : B.Queue j f (c k) (initial a k) [] false := by
    induction k with
    | zero => rw [h₀]; rfl
    | succ k ih =>
      have hi := ih (fun i hi => h i (by omega))
      have hm := delay_spec (h k (by omega)).1
      have hh := (chapter hf hi hm.1 hm.2).2.2.2
      rw [show (j, initial a k ++ [delay f (c k)]) = _ from (eqn k).symm,
        (h k (by omega)).2] at hh
      rw [hc]
      exact hh
  have hw (k) (h : E k) :
      B.accept (note j a k) ∧ f (c k+a k) = send ∧
      (∀ r (hr : r < (B.word (note j a k)).length),
        f (opening c a k + r) = press (B.word (note j a k))[r]) ∧
      B.Queue j f (c (k+1)) (initial a (k+1)) [] (B.last (note j a k)) := by
    have hm := delay_spec h.2
    have hh := chapter hf (hs k h.1) hm.1 hm.2
    dsimp only at hh
    rw [show (j, initial a k ++ [delay f (c k)]) = _ from (eqn k).symm] at hh
    rw [hc,initial_succ]; exact hh
  refine ⟨a,c,E,h₀,hc,?_,fun k h => (hw k h).1,fun _ h => (delay_spec h.2).1,
    fun k h => (hw k h).2.1,fun k h => (hw k h).2.2.1,?_,?_⟩
  · intro k h
    have h' := h.1 k (by omega)
    exact ⟨⟨fun i hi => h.1 i (by omega),h'.1⟩,h'.2⟩
  · intro k h he
    exact on_hold hf (he ▸ (hw k h).2.2.2)
  intro k hk he t ht
  have hl : L k := by
    rcases hk with rfl|⟨i,rfl,hi,hb⟩
    · intro _ hh; omega
    intro r hr
    rcases (Nat.lt_succ_iff.mp hr).eq_or_lt with rfl|h
    · exact ⟨hi.2,hb⟩
    exact hi.1 _ h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact not_not.mp fun hn => he ⟨hl,m,hn⟩

end Book

end Scroll

end Attainable
end
