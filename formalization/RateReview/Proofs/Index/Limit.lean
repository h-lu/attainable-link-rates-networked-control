module

public import RateReview.Proofs.Index.Menu

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}

open Scroll Gauge
variable {J Z : Type} [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J Z}


theorem line (j k) : split (real (tag j)) ≤ point (quote j k).1.1 := by
  unfold quote
  split_ifs
  · exact (bid_value j).symm.le
  · exact (bid_value j).symm.le
  intro i
  change _ ≤ point (stage j k) i
  rw [stage_value]
  exact le_add_of_nonneg_right (tolerance_pos _).le

theorem rules : Rules M P (menu b) τ Line.β Line.K := by
  refine ⟨fun w _ _ => Inside.cover
    ⟨_,Line.member (small (tag w.1)),fun i =>
      (add_zero _).le.trans (line _ (w.2.length-1) i)⟩ le_rfl Line.space.room,?_⟩
  intro k
  refine ⟨min (tolerance (k+4)) (1-(Line.β:ℝ)),lt_min (tolerance_pos _) (sub_pos.mpr Line.space.room),
    min_le_right ..,fun w _ _ h hw => ?_⟩
  change done (quote w.1 (w.2.length-1)) = false at h
  have he : family w.1 ≠ 3 := by intro he; rw [quote,ite_eq_left he] at h; cases h
  have hf : family w.1 ≠ 4 := by
    intro hf
    rw [quote,ite_eq_right he,ite_eq_left hf] at h; cases h
  change Inside Line.K (point (quote w.1 _).1.1) _
  rw [stage_eq he hf]
  refine ⟨_,Line.member (small (tag w.1)),fun i => ?_⟩
  change _ ≤ point (stage w.1 (w.2.length-1)) i
  rw [stage_value]
  exact add_le_add le_rfl ((min_le_left ..).trans
    (Slow.tol_down (by have := delay_le w.1 (w.2.length-1); omega)))

theorem outcome (h : Line.Outcome M P (menu b) τ X (split t) j x) :
    real (tag j) = t := by
  apply Line.eq_of_le
  rcases h with ⟨k,h⟩|⟨B,f,S,h⟩
  · have hh := h.limit
    rw [page] at hh
    exact (line j k).trans hh
  intro i
  by_contra! hn
  obtain ⟨m,hm⟩ := tolerance_small (sub_pos.mpr hn)
  let k := B m * 2^m
  have hl := S.floor h.rates (h.installed k) i m (Nat.le_succ k)
  rw [h.band,page] at hl
  linarith [line j k i]

theorem equality (h : Line.Outcome M P (menu b) τ X (split (real (Nat.pair i n))) j x) :
    j = key i n (witness j) := key_of (injective (outcome h))

theorem open_case (h : Line.Outcome M P (menu b) τ X v j x)
    (h₃ : family j ≠ 3) (h₄ : family j ≠ 4) :
    ∃ B f, ∃ S : Scene f, Infinite (menu b) τ X v j x B S := by
  apply h.resolve_left
  rintro ⟨k,hk⟩
  have hd := hk.done
  rw [page,stage_eq h₃ h₄] at hd
  cases hd

theorem closed_case (h : Line.Outcome M P (menu b) τ X v j x)
    (hf : family j = 3 ∨ family j = 4) :
    ∃ k, Line.Finished M P (menu b) τ v j x k := by
  apply h.resolve_right
  rintro ⟨B,f,S,hs⟩
  have hd := hs.next 0
  rw [page,quote] at hd
  split_ifs at hd
  · cases hd
  · cases hd
  tauto

end Index

end Attainable
end
