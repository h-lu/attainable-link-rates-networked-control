module

public import RateReview.Proofs.PathLogic

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def radiusD (τ : Row) : DNF :=
  match τ with
  | .base => eqD (varS 0) (constS (1,0))
  | .reserve => ltD (constS (1,0)) (varS 0)

def goodRadius (τ : Row) (a : Fraction) : Prop := Radius τ (rat a)
def safeAtBound (z : Plant × List ℕ × ℕ × Fraction) : Prop :=
  SafeThrough z.1 (coded z.1 (table z.2.1)) (rat z.2.2.2) z.2.2.1

def wins (τ : Row) (z : Plant × List ℕ × ℕ) : Prop :=
  ∃ r : ℝ, Radius τ r ∧ SafeThrough z.1 (coded z.1 (table z.2.1)) r z.2.2

theorem sat_radius (τ : Row) (r : ℝ) (x : List ℝ) :
    Sat (r :: x) (radiusD τ) ↔ Radius τ r := by cases τ <;> simp [radiusD,Radius,rat]

theorem fraction_surj (q : ℚ) : ∃ a : Fraction, rat a = q := by
  refine ⟨(q.num,q.den-1),?_⟩
  rw [rat_den,show den (q.num,q.den-1) = q.den from Nat.sub_add_cancel q.den_pos]
  exact Rat.num_div_den q

@[fun_prop] theorem pr_goodRadius (τ : Row) : PrimrecPred (goodRadius τ) := by
  apply decide_real (fun a => exD (andD (eqD (varS 0) (constS a)) (radiusD τ))) (by fun_prop)
  intro a
  simp [sat_radius,goodRadius]

@[fun_prop] theorem pr_safeAtBound : PrimrecPred safeAtBound := by
  apply decide_real (fun z => exD (andD (eqD (varS 0) (constS z.2.2.2))
    (safeD z.1 (z.2.1,z.2.2.1)))) (by fun_prop)
  intro z
  simp [sat_safe,safeAtBound]

@[fun_prop] theorem pr_wins (τ : Row) : PrimrecPred (wins τ) := by
  apply decide_real (fun z => exD (andD (radiusD τ) (safeD z.1 z.2))) (by fun_prop)
  rintro ⟨p,l,n⟩
  simp [sat_radius,sat_safe,wins]

def hasPeak (p : Plant) : Prop := ∃ P, CommonPeak p P

@[fun_prop] theorem pr_commonPeak :
    PrimrecPred (fun z : Plant × ℕ => CommonPeak z.1 z.2) := by
  apply (show PrimrecPred (fun z : Plant × ℕ => 2 ≤ z.2 ∧
    ∀ i ∈ List.range z.1.links.length, z.1.peaks.getD i 0 = z.2) by fun_prop).of_eq
  intro z
  exact and_congr_right fun _ => forall_range fun _ => Iff.rfl

@[fun_prop] theorem pr_hasPeak : PrimrecPred hasPeak := by
  apply (show PrimrecPred (fun p : Plant => CommonPeak p (max 2 (p.peaks.getD 0 0)))
    by fun_prop).of_eq
  intro p
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨P,hP,h⟩
  refine ⟨le_max_left _ _,fun e => ?_⟩
  have h₀ : p.peaks.getD 0 0 = P := h ⟨0,Nat.zero_lt_of_lt e.isLt⟩
  rw [h,h₀,max_eq_right hP]

/-- Enumeration of all legal successful first tables, with arbitrary real radius. -/
def firstTables (τ : Row) (p : Plant) : List (List ℕ) :=
  (tables p 1).flatMap fun l => if wins τ (p,l,1) then [l] else []

@[fun_prop] theorem pr_firstTables (τ : Row) : Primrec (firstTables τ) := by
  unfold firstTables; fun_prop

def firstCost (p : Plant) (l : List ℕ) : Budget p := fun e => cost (coded p (table l)) e 0

def generators (τ : Row) (p : Plant) : Set (Budget p) :=
  {x | ∃ l ∈ firstTables τ p, x = firstCost p l}

theorem first_mem {τ : Row} {p : Plant} {l : List ℕ} :
    l ∈ firstTables τ p ↔ l ∈ tables p 1 ∧ wins τ (p,l,1) := by
  rw [firstTables,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,hl⟩
    split at hl
    · rw [List.mem_singleton.mp hl]
      exact ⟨ha,by assumption⟩
    · contradiction
  · rintro ⟨hl,hw⟩
    exact ⟨l,hl,by simp [hw]⟩

theorem zero_generators {p : Plant} (hp : Valid p) (τ : Row) (X : Kind) :
    burstRegion p τ X (.fixed []) = upward (generators τ p) := by
  ext R
  rw [zero_iff_first hp]
  constructor
  · rintro ⟨s,r,hl,hr,hs,hw⟩
    let l := initial (serial s) (limit p 1)
    have ha : Agree p 1 (table l) (serial s) := agree_initial _ _ _
    refine ⟨_,⟨l,first_mem.mpr ⟨serial_table _ _,r,hr,?_⟩,rfl⟩,?_⟩
    · exact (ha.safe hp r).mpr ((serial_safe hl r 1).mpr hs)
    · intro e
      rw [firstCost,cost,ha.clock (by decide : 0 < 1),serial_time hl]
      exact hw e
  · rintro ⟨_,⟨l,hl,rfl⟩,hw⟩
    obtain ⟨_,r,hr,hs⟩ := first_mem.mp hl
    exact ⟨_,r,coded_legal hp (table l),hr,hs,hw⟩

end Effective

end Attainable
end
