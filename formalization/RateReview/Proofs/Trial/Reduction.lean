module

public import RateReview.Proofs.Trial.Answer

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Guard Wire

variable {P n j t : ℕ} {R : Prices P} {D : Solver R} {b : Excess} {B : ℝ}
  {S : Style b} {lo : Bool} {z : ℕ → Guard.Call (Cmd D)} {u : ℕ → Cmd D}
  {f : ℕ → Move} {q : ℕ → ℕ} {τ : Attainable.Row} {Y : Kind}

variable {I J : Type} [Fintype I] {M : Score.Machine I J (1/4)} {d : ℝ}
  {p : Plant}


open Branch

def price (R : Prices P) (S : Style b) (lo : Bool) (j : ℕ) (p : Plant) : Budget p :=
  fun e => rates R S lo j e

abbrev Model (D : Solver R) (S : Style b) (M : Score.Machine I J (1/4))
    (lo : Bool) (n : ℕ) (p : Plant) :=
  Realization (plan D S lo) (law D) (bank D M lo) n p

theorem solution (hw : Model D S M lo n p) (hh : Funded P lo b) (a : ℕ)
    (hj : j = number (Contest.target τ Y b) a) (hn : lo = true → n = j) :
    price R S lo j p ∈ burstRegion p τ Y b ↔ task (Contest.target τ Y b) a := by
  constructor
  · rintro ⟨s,B,hB,⟨hs,_,hy⟩,hb⟩
    obtain ⟨z,hz,⟨d,hd,hp⟩,hl,hr,hf⟩ := hw.low hs
    refine answer a hj hn hB (S := S) ?_ hz hd hp ?_ ?_
    · intro i hi
      let e : Link hub.net := ⟨i,hi⟩
      apply Limit.mono (c := cost s (hw.toChannel.link.symm e)) (hb _)
      intro t
      have hm : size D S lo (z t) i ≤ s.clock (hw.toChannel.link.symm e) t :=
        (realized D S lo (z t) e).symm.le.trans (hl _ _)
      exact Real.logb_le_logb_of_le (by norm_num)
        (Nat.cast_pos.mpr (bound D S lo (z t) i).1) (Nat.cast_le.mpr hm)
    · rintro (rfl|rfl)
      · exact hr hy
      exact hr hy.1
    rintro rfl; exact hf hy
  intro ha
  obtain ⟨u,d,B,hu,hd,hp,hB,hb,hr,hf⟩ := attain D S M a hj hn hh ha
  obtain ⟨s,hs,he,hr',hf'⟩ := hw.high hu hd clears hp
  have hcost : Bucket s (price R S lo j p) B := by
    intro e
    have hc : cost s e = fun t => top (size D S lo (schedule (launch u) t) e) := by
      funext t
      rw [cost,he,realized]
      rfl
    rw [hc]
    exact hb e (hw.toChannel.link e).isLt
  have hm := hcost.meets hs.legal (fun _ => rates_pos ..)
  refine ⟨s,B,hB,⟨hs,hm,?_⟩,hcost⟩
  cases Y with
  | A => trivial
  | C => exact hr' (hr (.inl rfl))
  | D => exact hcost.computable_kind (hr' (hr (.inr rfl)))
  | S => exact hf' (hf rfl)

theorem instance_family {shape goal : Plant → Prop} (ha : Geometry.Available shape)
    (hm : ∀ p, Valid p → shape p → goal p) (R : Prices P) (S : Style b)
    (hh : Funded P lo b) :
    ∃ p : ℕ → Plant, Primrec p ∧ ∀ n, Valid (p n) ∧ CommonPeak (p n) P ∧ goal (p n) ∧
      network (p n) = hub.net ∧
      ∀ τ Y a, let i := number (Contest.target τ Y b) a
        (lo = true → n = i) →
        (price R S lo i (p n) ∈ burstRegion (p n) τ Y b ↔ task (Contest.target τ Y b) a) := by
  obtain ⟨I,J,_,_,_,⟨M⟩⟩ := Score.exists_machine (by norm_num : (0:ℚ) < 1/4)
  obtain ⟨D⟩ := (game R).mission.solvable
  obtain ⟨p,hp,h⟩ := Branch.compile ha (plan D S lo) (law D) (bank D M lo)
  refine ⟨p,hp,fun n => ?_⟩
  obtain ⟨hshape,hw⟩ := h n
  exact ⟨hw.valid,hw.common,hm _ hw.valid hshape,hw.net,fun _ _ a => solution hw hh a rfl⟩

end Trial

end Attainable
end
