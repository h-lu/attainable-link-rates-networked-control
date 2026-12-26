module

public import RateReview.Proofs.Signal.Measurement

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry

open Label
variable {g : Net} {U K : Type} [Fintype K]
namespace System

variable {S : System g U K} {b : Body S.layout}


variable {x y : S.State} {v : Site g} {a : U} {l : S.D.Layer}

def updateAt (S : System g U K) (n : ℕ) (x : S.State) (u : Site g → U) :=
  fun i => S.rule i (u (S.home i)) n x

structure Stable (S : System g U K) (x : S.State) (v : Site g) (a : U)
    (r : Letter K) (q : S.D.History) : Prop where
  bound : ∀ i, |x (fresh i)| ≤ S.R
  input : ∀ i, ReadsBit (x (S.input v i)) (r i)
  range : ∀ l j, |S.prior x v a l j| ≤ 5/4
  small : ∀ l j, j ≠ S.D.prior q v a l → |S.prior x v a l j| ≤ 2*S.tune.tol

variable {q : S.D.History} {r : Letter K}

theorem stable_reset (ha : S.D.restart v a = true) (hb : ∀ i, |x (fresh i)| ≤ S.R)
    (hr : ∀ i, ReadsBit (x (S.input v i)) (r i)) : S.Stable x v a r q := by
  refine ⟨hb,hr,fun l j => ?_,fun l j hj => ?_⟩
  · simp only [prior,Monitor.source,ha,ite_true]
    split <;> norm_num
  · rw [S.D.prior_reset ha] at hj
    simp only [prior,Monitor.source,ha,ite_true,Ne.symm hj,ite_false,abs_zero]
    linarith [S.tune.pos]

namespace Stable

variable (h : S.Stable x v a r q)
include h

theorem value_range (l : S.D.Layer) (P) : S.value x v a l P ∈ Icc (0:ℝ) 1 := by
  have hh := weigh_range (h.bound (Sum.inl (v,none))) true
  have hw := S.tune.detect_range (u := fun i => x (S.input v i))
    (fun i => h.bound (Sum.inl (v,some i))) (h.range l) P
  exact ⟨mul_nonneg hh.1 hw.1,(mul_le_of_le_one_right hh.1 hw.2).trans hh.2⟩

theorem value_low {P} (hn : ¬ P (S.D.prior q v a l) r) :
    S.value x v a l P ≤ S.tune.tol := by
  have hh := weigh_range (h.bound (Sum.inl (v,none))) true
  have hw := S.tune.detect_range (u := fun i => x (S.input v i))
    (fun i => h.bound (Sum.inl (v,some i))) (h.range l) P
  exact le_trans (mul_le_of_le_one_left hw.1 hh.2)
    (S.tune.detect_low (u := fun i => x (S.input v i))
      (fun i => h.bound (Sum.inl (v,some i))) (h.range l) (h.small l) h.input hn)

theorem mem_bound (l : S.D.Layer) (j : S.D.Q) : |S.localMem x v a l j| ≤ S.H := by
  obtain ⟨h₁,h₂⟩ := h.value_range l (fun p b => S.D.step v a p b = j)
  unfold localMem
  rw [abs_le]
  constructor <;> nlinarith [S.H_pos]

theorem event_bounds (j : S.D.J) : - (S.H : ℝ) ≤ S.event x v a j ∧ S.event x v a j ≤ 10 := by
  obtain ⟨h₁,h₂⟩ := h.value_range S.D.top (S.D.bad j v a)
  unfold event
  constructor <;> nlinarith [S.H_pos]

theorem event_bound (j : S.D.J) : |S.event x v a j| ≤ S.H :=
  abs_le.mpr ⟨(h.event_bounds j).1,(h.event_bounds j).2.trans (by linarith [S.H_ge])⟩

theorem event_low {j : S.D.J} (hn : ¬ S.D.bad j v a (S.D.prior q v a S.D.top) r) :
    S.event x v a j ≤ -(S.H:ℝ)/2 := by
  have hv := (h.value_low (P := S.D.bad j v a) hn).trans S.tune.le
  unfold event
  nlinarith [S.H_ge]

theorem advance {a' : U} {r' : Letter K} {q' : S.D.History}
    (hq : ∀ l, q' v l = S.D.step v a (S.D.prior q v a l) r)
    (hb : ∀ i, |y (fresh i)| ≤ S.R)
    (hr : ∀ i, ReadsBit (y (S.input v i)) (r' i))
    (hm : ∀ l j, |y (S.cell v l j) - S.localMem x v a l j| ≤ 2) :
    S.Stable y v a' r' q' := by
  have he (l j) : |(1 + y (S.cell v l j) / S.H) -
      S.value x v a l (fun p b => S.D.step v a p b = j)| ≤ S.tune.tol := by
    have hp := S.H_pos
    rw [show (1 + y (S.cell v l j) / S.H) -
        S.value x v a l (fun p b => S.D.step v a p b = j) =
        (y (S.cell v l j) - S.localMem x v a l j) / S.H by
        unfold localMem; field_simp; ring,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (hm l j).trans (by rw [mul_comm]; exact S.acc)
  refine ⟨hb,hr,fun l j => ?_,fun l j hj => ?_⟩
  · unfold prior
    cases S.D.source v a' l with
    | none => dsimp only; split <;> norm_num
    | some i =>
      have hw := h.value_range i (fun p b => S.D.step v a p b = j)
      have hh := abs_le.mp (he i j)
      rw [abs_le]
      constructor <;> linarith [hw.1,hw.2,S.tune.le]
  · unfold prior
    unfold Monitor.prior at hj
    cases hi : S.D.source v a' l with
    | none =>
      simp [hi] at hj
      simp only [Ne.symm hj,ite_false,abs_zero]
      linarith [S.tune.pos]
    | some i =>
      simp only [hi,Option.map_some,Option.getD_some,hq] at hj
      have hw := h.value_range i (fun p b => S.D.step v a p b = j)
      have hw' := h.value_low (l := i) (P := fun p b => S.D.step v a p b = j) (Ne.symm hj)
      have hh := abs_le.mp (he i j)
      rw [abs_le]
      constructor <;> linarith [hw.1,S.tune.pos]

end Stable

end System

end Signal

end Attainable
end
