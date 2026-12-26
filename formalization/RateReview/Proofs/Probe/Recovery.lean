module

public import RateReview.Proofs.Probe.Rules

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Probe
open Effective Score Grid

variable {S A : Type} {E : Screen S} (D : Law S A E) {u : ℕ → A} {t : ℕ}

variable {D} {x : Bits → ℕ → View E.X} {y : Bits → ℕ → E.X}

theorem Fair.row (h : Fair D u x y t) (i j : ℕ) (hi : i ≤ t+1) (hj : j ≤ t+1) :
    Rule D (u t) (old u (x (query i)) t) (label (t+1) i j)
      (x (query i) t) (y (query j) t) := by
  simpa only [compareAt,at_query hi,at_query hj] using h (query i) (query j)

theorem Fair.views (h : Fair D u x y t)
    (hv : ∀ i ≤ t, center D (old u (x (query i)) t) = E.render (D.state u t) i)
    (ht : D.Through u t) :
    ∀ i ≤ t+1, x (query i) t = E.view (D.state u t) i := by
  let z := E.render (D.state u t)
  have hy (i) (hi : i ≤ t+1) : y (query i) t = z i := by
    have r := h.row i i hi hi
    rw [← r.same (by simp [label]),r.vertical]
    by_cases he : i = t+1
    · rw [ite_eq_left (by simp [label,he])]
      exact (ht.fits i (by omega)).symm
    rw [ite_eq_right (by simp [label,he])]
    exact hv i (by omega)
  intro i hi
  have r := h.row i i hi hi
  let w := x (query i) t
  have h₁ : w.left = if i = 0 then E.blank else z (i-1) := by
    split
    · next he => exact r.before (by simp [label,he])
    · rw [← hy (i-1) (by omega)]
      exact (h.row i (i-1) hi (by omega)).left (by simp [label]; omega)
  have h₂ : w.right = z (i+1) := by
    rcases hi.eq_or_lt with rfl|hl
    · exact (r.after (by simp [label])).trans (ht.fits _ (by omega)).symm
    · rw [← hy (i+1) hl]
      exact (h.row i (i+1) hi hl).right (by simp [label])
  have h₃ : w.here = z i := (r.same (by simp [label])).trans (hy i hi)
  have h₄ : w.first = decide (i=0) := r.first
  change w = window E.blank z i
  exact (show w = ⟨w.first,w.left,w.here,w.right⟩ from rfl).trans <|
    by rw [h₁,h₂,h₃,h₄]; rfl

theorem recover {t : ℕ} (h : ∀ i ≤ t, Fair D u x y i) :
    D.Through u (t+1) ∧ ∀ i ≤ t+1, x (query i) t = E.view (D.state u t) i := by
  have hh : D.Through u t ∧
      ∀ i ≤ t, center D (old u (x (query i)) t) = E.render (D.state u t) i := by
    cases t with
    | zero => exact ⟨by simp [Law.Through],fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; rfl⟩
    | succ t =>
      obtain ⟨ht,hv⟩ := recover (t := t) (fun i hi => h i (by omega))
      refine ⟨ht,fun i hi => ?_⟩
      rw [old,center,hv i hi]
      exact D.advance (ht t (by omega)) i
  have hu := (h t le_rfl).views hh.2 hh.1
  refine ⟨fun i hi => ?_,hu⟩
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
  · apply (D.next_iff hh.1 _).mp
    intro j hj
    rw [length_initial] at hj
    rw [hh.1.view,← hu j (by omega)]
    exact ((h i le_rfl).row j j (by omega) (by omega)).test
  exact hh.1 _ hi
termination_by t

end Probe

end Attainable
end
