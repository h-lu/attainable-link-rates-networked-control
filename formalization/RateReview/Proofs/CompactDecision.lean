module

public import RateReview.Proofs.StateLogic

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Metric

theorem state_cons {p : Plant} {a : State p} {x : List ℝ} {o : ℕ} (r : ℝ)
    (h : RepresentsState x (stateVars p o) a) :
    RepresentsState (r :: x) (stateVars p (1+o)) a := state_skip [r] h

theorem state_after {p : Plant} {a : State p} {x : List ℝ} {o : ℕ} (b : State p)
    (h : RepresentsState x (stateVars p o) a) :
    RepresentsState (flatten p b ++ x) (stateVars p (width p+o)) a := by
  simpa only [width_flatten] using state_skip (flatten p b) h

theorem scalar_after {p : Plant} (b : State p) (r : ℝ) (x : List ℝ) :
    polyValue (varS (width p)) (flatten p b ++ r :: x) = r := by
  rw [val_var,List.getD_append_right _ _ _ _ (width_flatten _ _).le,width_flatten,
    Nat.sub_self,List.getD_cons_zero]

theorem closedBall_cube {p : Plant} {r : ℝ} (hr : 0 ≤ r) {a b : State p} :
    b ∈ closedBall a r ↔ InCube p r a b := by
  rw [mem_closedBall,dist_eq_norm_sub,pi_norm_le_iff_of_nonneg hr]
  simp only [pi_norm_le_iff_of_nonneg hr,Pi.sub_apply,Real.norm_eq_abs,InCube]

def ballGoal (p : Plant) (c : DNF) : DNF :=
  allN (width p) (impD (cubeD p (varS (width p),stateVars p (width p + 1),stateVars p 0)) c)

def closedD (p : Plant) : DNF :=
  let g := goalD p (stateVars p 0)
  allN (width p) (impD (notD g)
    (exD (andD (ltD [] (varS 0)) (ballGoal p (notD g)))))

def boundedD (p : Plant) : DNF :=
  let g := goalD p (stateVars p 0)
  exN (width p) (exD (andD (leD [] (varS 0))
    (allN (width p) (impD g
      (cubeD p (varS (width p),stateVars p (width p + 1),stateVars p 0))))))

def nonemptyD (p : Plant) : DNF := exN (width p) (goalD p (stateVars p 0))

@[fun_prop] theorem pr_ballGoal : Primrec (fun t : Plant × DNF => ballGoal t.1 t.2) := by
  unfold ballGoal
  fun_prop

@[fun_prop] theorem pr_closedD : Primrec closedD := by
  unfold closedD
  fun_prop

@[fun_prop] theorem pr_boundedD : Primrec boundedD := by
  unfold boundedD
  fun_prop

@[fun_prop] theorem pr_nonemptyD : Primrec nonemptyD := by
  unfold nonemptyD
  fun_prop

variable (p : Plant)

theorem ballGoal_correct (a b : State p) (r : ℝ) (hr : 0 ≤ r) :
    Sat (flatten p b ++ r :: (flatten p a ++ []))
      (cubeD p (varS (width p),stateVars p (width p+1),stateVars p 0)) ↔
      b ∈ closedBall a r := by
  rw [closedBall_cube hr,sat_cube _ (state_after b (state_cons r (state_head a [])))
    (state_head b _),scalar_after]

theorem closed_correct : Sat [] (closedD p) ↔ IsClosed (target p) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  unfold closedD
  rw [sat_all_state]
  apply forall_congr'
  intro a
  rw [sat_imp,sat_not,(state_head a []).goal,mem_compl_iff]
  refine imp_congr_right fun _ => ?_
  rw [sat_ex,nhds_basis_closedBall.mem_iff]
  apply exists_congr
  intro r
  rw [sat_and,sat_lt,val_nil,val_var,List.getD_cons_zero]
  refine and_congr_right fun hr => ?_
  rw [ballGoal,sat_all_state]
  change _ ↔ ∀ b : State p, b ∈ closedBall a r → b ∈ (target p)ᶜ
  apply forall_congr'
  intro b
  rw [sat_imp,ballGoal_correct p a b r hr.le,sat_not,(state_head b _).goal,mem_compl_iff]

theorem bounded_correct : Sat [] (boundedD p) ↔ Bornology.IsBounded (target p) := by
  have he : Bornology.IsBounded (target p) ↔
      ∃ a : State p, ∃ r : ℝ, 0 ≤ r ∧ target p ⊆ closedBall a r := by
    constructor
    · intro h
      obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0 : State p)).mp h
      exact ⟨0,max r 0,le_max_right _ _,hr.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    · rintro ⟨_,_,_,h⟩
      exact isBounded_closedBall.subset h
  rw [he]
  unfold boundedD
  rw [sat_ex_state]
  apply exists_congr
  intro a
  rw [sat_ex]
  apply exists_congr
  intro r
  rw [sat_and,sat_le,val_nil,val_var,List.getD_cons_zero]
  refine and_congr_right fun hr => ?_
  rw [sat_all_state]
  change _ ↔ ∀ b : State p, b ∈ target p → b ∈ closedBall a r
  apply forall_congr'
  intro b
  rw [sat_imp,(state_head b _).goal,ballGoal_correct p a b r hr]

theorem nonempty_correct : Sat [] (nonemptyD p) ↔ (target p).Nonempty := by
  rw [nonemptyD,sat_ex_state]
  exact exists_congr fun a => (state_head a []).goal

@[fun_prop] theorem pr_compact : PrimrecPred (fun p => IsCompact (target p)) := by
  apply decide_real (fun p => andD (closedD p) (boundedD p)) (by fun_prop)
  intro p
  rw [sat_and,closed_correct,bounded_correct,Metric.isCompact_iff_isClosed_bounded]

@[fun_prop] theorem pr_nonempty : PrimrecPred (fun p => (target p).Nonempty) :=
  decide_real nonemptyD pr_nonemptyD nonempty_correct

end Effective

end Attainable
end
