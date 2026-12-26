module

public import RateReview.Proofs.Gauge.Pair

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Gauge
open Effective Grid Storage Score Speed

variable {I J A C : Type} [Fintype I] [Fintype J] {n m k t N : ℕ}
variable {M : Meter I A} {P : Meter J C} {x : V I J} {l : List A} {r : List C}
    {u : ℕ → Op} {h : ℕ → H A C} {i j : ℕ} {δ : ℝ}


theorem Both.left_step (hx : Both M P n m l r x) {a : Option A} {n' l'}
    (he : ∀ i, action M n l a i = M.column n' l' i) :
    Both M P n' m l' r (Step.high 0 x (pushL M a)) := by
  rw [pushL,Step.high_update]
  have hu : fst (pair 1 (fun i => (Sum.elim (fun j => left (M.update a j))
      (fun j => right (.hold j)) i).act (data x))) =
      fun i => (M.update a i).act (fst x) := funext fun _ => act_left _ _
  have hv : snd (pair 1 (fun i => (Sum.elim (fun j => left (M.update a j))
      (fun j => right (.hold j)) i).act (data x))) =
      fun j => snd x j/4 :=
    funext fun j => (act_right (.hold j) _).trans (Storage.Row.hold_act ..)
  unfold Both
  rw [hu,hv]
  exact ⟨increment M hx.1 he,quarter P hx.2⟩

theorem Both.right_step (hx : Both M P n m l r x) {a : Option C} {m' r'}
    (he : ∀ i, action P m r a i = P.column m' r' i) :
    Both M P n m' l r' (Step.high 0 x (pushR P a)) := by
  rw [pushR,Step.high_update]
  have hu : fst (pair 1 (fun i => (Sum.elim (fun j => left (.hold j))
      (fun j => right (P.update a j)) i).act (data x))) =
      fun i => fst x i/4 :=
    funext fun i => (act_left (.hold i) _).trans (Storage.Row.hold_act ..)
  have hv : snd (pair 1 (fun i => (Sum.elim (fun j => left (.hold j))
      (fun j => right (P.update a j)) i).act (data x))) =
      fun j => (P.update a j).act (snd x) := funext fun _ => act_right _ _
  unfold Both
  rw [hu,hv]
  exact ⟨quarter M hx.1,increment P hx.2 he⟩

theorem Both.pause (hx : Both M P n m l r x) :
    Both M P n m l r (Step.high 0 x .pause) := by
  rw [Step.high_pause]
  exact ⟨quarter M hx.1,quarter P hx.2⟩

theorem Both.testL (hx : Both M P n m l r x) :
    Step.high 0 x (program M P .scan (.inl none)) none ≤ 7 ↔ M.w.act (M.column n l) ≤ 0 := by
  obtain ⟨a,ha,he⟩ := hx.1
  rw [program,Step.high_read,act_left,he,scale]
  simp [pair,Storage.zero,← not_lt,mul_pos_iff_of_pos_right ha]

theorem Both.testR (hx : Both M P n m l r x) :
    Step.high 0 x (program M P .scan (.inr none)) none ≤ 7 ↔ P.w.act (P.column m r) ≤ 0 := by
  obtain ⟨a,ha,he⟩ := hx.2
  rw [program,Step.high_read,act_right,he,scale]
  simp [pair,Storage.zero,← not_lt,mul_pos_iff_of_pos_right ha]

abbrev X (M : Meter I A) (P : Meter J C) (u : ℕ → Op) (h) :=
  (program M P).high 0 u h

theorem waiting (hx : Both M P n m l r (X M P u h i)) (hi : i ≤ j)
    (hh : ∀ t, i ≤ t → t < j → u t = .pause) :
    Both M P n m l r (X M P u h j) := by
  induction j,hi using Nat.le_induction with
  | base => exact hx
  | succ t ht ih =>
    rw [X,Program.high,hh t ht (by omega),program]
    exact (ih (fun s hs hs' => hh s hs (by omega))).pause

theorem quiet {a : Op} (hs : a ≠ .seal) (ht : a ≠ .scan) (v) :
    Step.high 0 x (program M P a v) none = 1 := by
  cases a <;> first | contradiction | simp [program,pushL,pushR,pair,Step.high_pause]

def Through (M : Meter I A) (P : Meter J C) (u : ℕ → Op) (δ : ℝ) (N : ℕ) :=
  ∀ h t, t < N → X M P u h (t+1) none ≤ 7-δ

theorem sealed (hp : Through M P u δ N) (ht : t < N) (he : u t = .seal) : δ ≤ 0 := by
  have hh := hp (fun _ => .inl none) t ht
  rw [X,Program.high,he,program,Step.high_boundary] at hh
  change 7 ≤ 7-δ at hh; linarith

end Gauge

end Attainable
end
