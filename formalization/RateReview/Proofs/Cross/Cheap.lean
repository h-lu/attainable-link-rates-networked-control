module

public import RateReview.Proofs.Cross.Credit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

def Exact (F : Pair g) (w : Channel g K U 2 p) (s : Protocol p) (t : ℕ) (q : Pulse) :=
  ∀ e, s.clock (w.link.symm e) t = size F q e

def Cheap (F : Pair g) (w : Channel g K U 2 p) (s : Protocol p) (z : Time) (t : ℕ) :=
  row (z t) ∧ Exact F w s t (z t)

def Covers (F : Pair g) (w : Channel g K U 2 p) (s : Protocol p) (z : Time) :=
  ∀ t e, size F (z t) e ≤ s.clock (w.link.symm e) t

theorem surcharge (hl : Legal p s) (h : Covers F w s z) (t) :
    amount (z t) - 3/2 + (if Exact F w s t (z t) then 0 else 1) ≤ surplus F w s t := by
  let extra (e : Link g) := cost s (w.link.symm e) t - Real.logb 2 (size F (z t) e : ℝ)
  have he (e) : 0 ≤ extra e :=
    sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num)
      (Nat.cast_pos.mpr (Duo.bound F.port (color (z t)) e).1) (Nat.cast_le.mpr (h t e)))
  rw [← ideal w F (z t)]
  have hh : (if Exact F w s t (z t) then (0:ℝ) else 1) ≤ ∑ e, extra e := by
    split
    · exact Finset.sum_nonneg fun e _ => he e
    next hn =>
      unfold Exact at hn
      push Not at hn
      obtain ⟨e,ha⟩ := hn
      apply le_trans _ (Finset.single_le_sum (fun e _ => he e) (Finset.mem_univ e))
      have hw : s.clock (w.link.symm e) t ≤ 2 := (hl.1 _ _).2.trans_eq (w.common.2 _)
      have hm : 1 ≤ size F (z t) e := (Duo.bound ..).1
      have ht := h t e
      simp [extra,cost,show size F (z t) e = 1 by omega,
        show s.clock (w.link.symm e) t = 2 by omega]
  apply (add_le_add le_rfl hh).trans
  rw [← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  unfold extra
  ring

theorem exceptions (hv : Frame.Valid z) (ha : Attains p .reserve X s (Duo.budget F.port p))
    (h : Covers F w s z) : Queue.Sparse (fun i => ¬Cheap F w s z i) := by
  apply sparse (d := fun i => bank (z i)) (small w ha) (fun _ => nonneg _)
  intro i
  have h₁ := surcharge ha.1.legal h i
  have h₂ := maintain (hv.step i)
  by_cases hr : row (z i) <;> by_cases he : Exact F w s i (z i) <;>
    simp [Queue.penalty,Cheap,hr,he] at h₁ h₂ ⊢ <;> linarith

theorem interval (hv : Frame.Valid z) (ha : Attains p .reserve X s (Duo.budget F.port p))
    (h : Covers F w s z) (N : ℕ) : ∃ k, ∀ j < N, Cheap F w s z (k+j) := by
  simpa only [not_not] using Queue.intervals (exceptions hv ha h) N

end Cross

end Attainable
end
