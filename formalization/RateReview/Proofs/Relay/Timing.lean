module

public import RateReview.Proofs.Relay.Phase

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Relay
open Effective Score Grid Counter


open Mission Phase
variable {A : Type} [Fintype A] {M : Mission A} {D : M.Solver}


def beginAt (n : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => n+1
  | i+1 => p i+1

structure Timing (e : ℕ → Event A) (n : ℕ) (f : ℕ → A) (p : ℕ → ℕ) : Prop where
  load : ∀ i < n, e i = .load
  start : e n = .start
  le : ∀ i, beginAt n p i ≤ p i
  atTime : ∀ i, e (p i) = .mark (f i)
  wait : ∀ i t, beginAt n p i ≤ t → t < p i → e t = .wait

namespace Timing
variable {e : ℕ → Event A} {n} {f : ℕ → A} {p} (h : Timing e n f p)
include h
omit [Fintype A]

theorem first (i) : n+1+i ≤ beginAt n p i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact Nat.succ_le_succ (ih.trans (h.le i))

theorem strict : StrictMono p := strictMono_nat_of_lt_succ fun i => h.le (i+1)

theorem index (t : ℕ) (ht : n < t) : ∃ i, beginAt n p i ≤ t ∧ t ≤ p i := by
  have hex : ∃ i, t ≤ p i := ⟨t,h.strict.id_le _⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  cases he : Nat.find hex with
  | zero => exact ht
  | succ k =>
    exact lt_of_not_ge (Nat.find_min hex (by omega : k < Nat.find hex))

theorem locate {a t} (ht : e t = .mark a) : ∃ i, p i = t ∧ f i = a := by
  have h' : n < t := by
    rcases lt_trichotomy t n with h₁|rfl|h₁
    · rw [h.load t h₁] at ht; contradiction
    · rw [h.start] at ht; contradiction
    exact h₁
  obtain ⟨i,hi,hj⟩ := h.index _ h'
  rcases hj.eq_or_lt with rfl|hh
  · exact ⟨i,rfl,Event.mark.inj ((h.atTime i).symm.trans ht)⟩
  rw [h.wait _ _ hi hh] at ht
  contradiction

end Timing

namespace Walk

variable {W : Walk D} {n : ℕ} {f : ℕ → A} {p : ℕ → ℕ}

structure Runs (W : Walk D) (n : ℕ) (f : ℕ → A) (p : ℕ → ℕ) : Prop where
  opens : W.Opens n
  valid : M.accepts n f
  trace : ∀ j, W.After j (M.state n f j) (beginAt n p j) (f j) (p j)

theorem Runs.time (h : W.Runs n f p) : Timing W.event n f p :=
  ⟨fun _ hi => ((loaded h.opens).1 _ hi).1,(loaded h.opens).2.1,
    fun i => (h.trace i).1.1,fun i => (h.trace i).2.2.1,
    fun i t ha hb => ((h.trace i).1.2 t ha hb).2⟩

theorem Runs.good (h : W.Runs n f p) : W.Good := by
  intro i
  rcases lt_trichotomy i n with hi|rfl|hi
  · exact ((loaded h.opens).1 i hi).2
  · exact (loaded h.opens).2.2.1
  obtain ⟨j,hj,hk⟩ := h.time.index _ hi
  rcases hk.eq_or_lt with rfl|hk
  · exact (h.trace j).2.1
  exact ((h.trace j).1.2 i hj hk).1

theorem Runs.atStart (h : W.Runs n f p) (i) :
    W.Ready i (M.state n f i) (beginAt n p i) := by
  cases i with
  | zero => exact (loaded h.opens).2.2.2
  | succ i => exact (h.trace i).2.2.2.1

theorem Runs.freezes (h : W.Runs n f p) (hp : PeriodicTail W.event) :
    M.freezes n f := by
  obtain ⟨k,d,hd,hp⟩ := hp
  let i := k+d
  cases he : M.state n f (i+1) with
  | inr b => exact ⟨_,b,he⟩
  | inl m =>
    have hx := (h.trace (i+1)).2.2.2.2 m he
    change p i+1+(i+1) ≤ p (i+1) at hx
    have hb : k ≤ p i := (show k ≤ i from Nat.le_add_right _ _).trans (h.time.strict.id_le _)
    have hh := h.time.wait (i+1) (p i+d) (show p i+1 ≤ _ by omega)
      (by unfold i at *; omega)
    rw [hp _ hb,h.time.atTime] at hh
    contradiction

/-- Recursion on the set of ready configurations chooses one completed
cycle at a time. The invariant may prescribe the input sequence. -/
theorem runs_of (ho : W.Opens n) (R : ℕ → Memory A → Prop) (hR : R 0 (.inl n))
    (h : ∀ j m i, R j m → W.Ready j m i →
      ∃ a k, M.good a m ∧ W.After j m i a k ∧ R (j+1) (M.act a m)) :
    ∃ f p, W.Runs n f p ∧ ∀ j, R j (M.state n f j) := by
  let X (j : ℕ) := {z : Memory A × ℕ // R j z.1 ∧ W.Ready j z.1 z.2}
  have H (j) (x : X j) := h j x.val.1 x.val.2 x.property.1 x.property.2
  choose a k hv ht hr using H
  let r : (j : ℕ) → X j := Nat.rec
    (motive := X) ⟨(.inl n,n+1),hR,(loaded ho).2.2.2⟩
    fun j x => ⟨(M.act (a j x) x.val.1,k j x+1),hr j x,(ht j x).2.2.2.1⟩
  let f j := a j (r j)
  let p j := k j (r j)
  have he (j) : M.state n f j = (r j).val.1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Mission.state,ih]
  have hi (j) : beginAt n p j = (r j).val.2 := by cases j <;> rfl
  exact ⟨f,p,⟨ho,fun i => by rw [he]; exact hv i (r i),
      fun i => by rw [he,hi]; exact ht i (r i)⟩,
    fun i => by rw [he]; exact (r i).property.1⟩

theorem read (ho : W.Opens n) (hw : W.Good) : ∃ f p, W.Runs n f p := by
  obtain ⟨f,p,h,_⟩ := runs_of ho (fun _ _ => True) trivial (by
    intro j m i _ hi
    obtain ⟨a,ha⟩ := ask_exists hi hw
    obtain ⟨hg,k,hk⟩ := process hi ha (.inl hw)
    exact ⟨a,k,hg,hk,trivial⟩)
  exact ⟨f,p,h⟩

end Walk


end Relay

end Attainable
end
