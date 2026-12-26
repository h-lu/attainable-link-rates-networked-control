module

public import RateReview.Proofs.Line.Union

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Line
open Effective Grid Rhythm Offer Offerings Ledger Universal

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ} {s t r : ℝ}
    {p : Plant} {τ : Attainable.Row} {X : Kind} {v : Vec 4}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R T : Menu 4} {f : Tape 4} {B : Amount}


def endPrice (j : ℕ) : ℝ := if j=0 then 1/4 else 3/4

def endCost (j : ℕ) := vector (if j=0 then (1,3) else (3,3))

theorem end_eq (j) : point (endCost j) = split (endPrice j) := by
  rw [endCost,point_vector]
  unfold endPrice
  split <;> norm_num [rat]

theorem end_mem (j) : endPrice j ∈ segment := by
  unfold endPrice segment; split <;> norm_num

theorem subpeak_of_box (hx : v ∈ box 4 h) : v ∈ subpeak 4 β := fun i =>
  ⟨(hx i).1,(hx i).2.trans_lt (by norm_num [h,β])⟩

theorem low (ht : t ∈ segment) : split t 0 < 1 :=
  ((subpeak_of_box (inside ht) 0).2).trans space.room

def endpoints : Terminal 4 false where
  ok _ := True
  bid := endCost
  active := false
  debt _ := (0,0,0)
  ca := (PR.propConst _).computablePred
  cb := by unfold endCost; fun_prop
  cd := .const _
  enabled := by simp
  unit j _ := by
    intro i
    have hu := subpeak_of_box (inside (end_mem j)) i
    rw [end_eq]
    exact ⟨hu.1,hu.2.le.trans space.room.le⟩

theorem end_rules : Rules M P endpoints.menu τ β K := by
  refine ⟨?_,fun _ => ⟨1-(β:ℝ),sub_pos.mpr space.room,le_rfl,
    fun _ _ _ h' => (Bool.false_ne_true h'.symm).elim⟩⟩
  intro w _ _
  apply Inside.cover _ (le_refl 0) space.room
  refine ⟨_,member (end_mem w.1),?_⟩
  change ∀ i, split (endPrice w.1) i + 0 ≤ point (endCost w.1) i
  simp [end_eq]

theorem end_offer (M : Speed.Meter I A) (P : Speed.Meter J C) (τ X j) :
    Presents M P endpoints.menu τ X (split (endPrice j)) := by
  refine Presents.finish M P X (nonneg (end_mem j)) (j := j) rfl
    ⟨trivial,by simp [Scroll.note]⟩ (fun h' => (Bool.false_ne_true h').elim)
    (fun _ h' => (Bool.false_ne_true h').elim) rfl ?_
  exact (end_eq j).le

theorem Outcome.end_of (h : Outcome M P endpoints.menu τ X v j x) :
    split (endPrice j) ≤ v := by
  rcases h with ⟨k,hk⟩|⟨B,f,S,hS⟩
  · exact (end_eq j).symm.le.trans hk.limit
  exact (Bool.false_ne_true (hS.next 0).symm).elim

def line : Menu 4 := combine universal endpoints.menu

theorem rules : Rules M P line τ β K := combine_rules universal_rules end_rules

def hit (X : Kind) (v : Vec 4) :=
  (∃ j, split (endPrice j) ≤ v) ∨ (X = .A ∧ ∃ j x, Admits j x ∧ split (price j x) ≤ v)

def data : RangeData 4 := ⟨K,fun X => box 4 h ∩ {v | v ∈ interior K ∨ hit X v}⟩

theorem hit_of (h : Outcome M P line τ X v j x) : hit X v := by
  rcases h.part with hw|hw
  · obtain ⟨ha,hX,he⟩ := hw.universal_of
    exact .inr ⟨hX,_,_,ha,he⟩
  exact .inl ⟨_,hw.end_of⟩

end Line

end Attainable
end
