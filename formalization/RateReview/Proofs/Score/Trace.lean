module

public import RateReview.Proofs.Score.Halting

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


def Op.loss : Op → Store → ℤ
  | .test i j, s => ((s i : ℤ) - s j)^2
  | _, _ => 0

theorem Op.loss_nonneg (a : Op) (s : Store) : 0 ≤ a.loss s := by
  cases a <;> simp [loss,sq_nonneg]

theorem Op.loss_zero (a : Op) (s : Store) : a.loss s = 0 ↔ a.ok s := by
  cases a <;> simp [loss,ok,sub_eq_zero]

structure Data (C : Chart) where
  q : C.Q
  s : Store
  error : ℤ

variable {C : Chart}

def start (C : Chart) (n : ℕ) : Data C := ⟨C.start,initialStore n,0⟩

def load (x : Data C) : Data C := { x with s := Function.update x.s 0 (x.s 0 + 1) }

theorem load_start (C : Chart) (n : ℕ) : load (start C n) = start C (n+1) := by
  simp [load,start,initialStore]

def flag (q : C.Q) (x : Data C) : ℤ := if x.q = q then 1 else 0

def tick (x : Data C) (a : C.A) : Data C :=
  ⟨C.dst a, (C.act a).step x.s, x.error + (1 - flag (C.src a) x) + (C.act a).loss x.s⟩

def result (x : Data C) := 2 * flag C.stop x - 1 - 2 * x.error

theorem tick_nonneg {x : Data C} (h : 0 ≤ x.error) (a : C.A) :
    0 ≤ (tick x a).error := by
  have := Op.loss_nonneg (C.act a) x.s
  simp only [tick,flag]
  split <;> omega

theorem tick_zero {x : Data C} (h : 0 ≤ x.error) (a : C.A) :
    (tick x a).error = 0 ↔ x.error = 0 ∧ x.q = C.src a ∧ (C.act a).ok x.s := by
  have := Op.loss_nonneg (C.act a) x.s
  rw [← Op.loss_zero]
  simp only [tick,flag]
  split <;> grind

theorem result_ne (x : Data C) : result x ≠ 0 := by unfold result; omega

theorem result_pos {x : Data C} (h : 0 ≤ x.error) :
    0 < result x ↔ x.error = 0 ∧ x.q = C.stop := by
  simp only [result,flag]
  split <;> grind

theorem run_trace (x : Data C) (l : List C.A) (h : 0 ≤ x.error) :
    let y := l.foldl tick x
    0 ≤ y.error ∧ (y.error = 0 → x.error = 0 ∧ Path C x.q x.s y.q y.s) := by
  induction l generalizing x with
  | nil => exact ⟨h,fun he => ⟨he,.refl ..⟩⟩
  | cons a l ih =>
    obtain ⟨hn,h'⟩ := ih _ (tick_nonneg h a)
    refine ⟨hn,fun he => ?_⟩
    obtain ⟨ht,hp⟩ := h' he
    obtain ⟨he',hq,hv⟩ := (tick_zero h a).mp ht
    exact ⟨he',(Path.tail a (by rw [hq]; exact .refl ..) hv).trans hp⟩

theorem Path.trace {q r : C.Q} {s t : Store} (h : Path C q s r t) :
    ∃ l : List C.A, l.foldl tick ⟨q,s,0⟩ = ⟨r,t,0⟩ := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | tail a _ ha ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨l++[a],?_⟩
    rw [List.foldl_append,hl]
    simp [tick,flag,Op.loss_zero _ _ |>.mpr ha]

theorem result_iff (C : Chart) (n : ℕ) :
    (∃ l : List C.A, 0 < result (l.foldl tick (start C n))) ↔ Accepts C n := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨hn,h⟩ := run_trace (start C n) l le_rfl
    obtain ⟨he,hq⟩ := (result_pos hn).mp hl
    have hp := (h he).2
    rw [hq] at hp
    exact ⟨_,hp⟩
  · rintro ⟨s,h⟩
    obtain ⟨l,hl⟩ := Path.trace h
    refine ⟨l,?_⟩
    rw [start,hl]
    norm_num [result,flag]

end Score

end Attainable
end
