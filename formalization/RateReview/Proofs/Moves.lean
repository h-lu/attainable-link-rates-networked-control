module

public import RateReview.Proofs.CommandEval

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def readD (z : Trial) (u : List Poly × ℕ) : DNF :=
  everyD (List.range z.1.nodes.length) fun v =>
    let obs := (dataAt z.1 v).2.2
    let i := (z.2.2.getD u.2 []).getD v 0
    andD (boolD (decide (i < obs.length))) (holdsD (obs.getD i []) (block z.1 (u.1,v)))

def move (z : Trial) (u : List Poly × ℕ) : List Poly :=
  (List.range z.1.nodes.length).flatMap fun v =>
    let d := dataAt z.1 v
    let a := (d.1.getD (commandAt z (v,u.2)) []).map constS
    d.2.1.map fun f => substS f (block z.1 (u.1,v) ++ a)

def stepD (z : Trial) (u : Poly × List Poly × ℕ × List Poly) : DNF :=
  andD (readD z (u.2.1,u.2.2.1))
    (cubeD z.1 (u.1,move z (u.2.1,u.2.2.1),u.2.2.2))

def depthD (p : Plant) (o : ℕ) : DNF :=
  allN (width p) (impD (cubeD p (constS p.depth,stateVars p (width p + o),stateVars p 0))
    (goalD p (stateVars p 0)))

@[fun_prop] theorem pr_readD : Primrec (fun t : Trial × List Poly × ℕ => readD t.1 t.2) := by
  unfold readD
  fun_prop

@[fun_prop] theorem pr_move : Primrec (fun t : Trial × List Poly × ℕ => move t.1 t.2) := by
  unfold move
  fun_prop

@[fun_prop] theorem pr_stepD : Primrec (fun t : Trial × Poly × List Poly × ℕ × List Poly => stepD t.1 t.2) := by
  unfold stepD
  fun_prop

@[fun_prop] theorem pr_depthD : Primrec (fun t : Plant × ℕ => depthD t.1 t.2) := by
  unfold depthD
  fun_prop


variable {p : Plant} {x : List ℝ} {u w : List Poly} {a b : State p}
    {h : ReadHistory} {y : ℕ → Vertex p → ℕ} {n t : ℕ}

theorem sat_read (hy : Records h n y) (ht : t < n) (l : List ℕ) (ha : RepresentsState x u a) :
    Sat x (readD (p,l,h) (u,t)) ↔ ∀ v, Reading p v (a v) (y t v) := by
  simp only [readD,sat_every]
  apply forall_range
  intro v
  simp only [dataAt_fin,hy _ ht,getD_ofFn,sat_and,sat_bool,decide_eq_true_eq,sat_holds,ha.block]
  rfl

theorem move_correct (hy : Records h n y) (ht : t < n) (l : List ℕ) (ha : RepresentsState x u a) :
    RepresentsState x (move (p,l,h) (u,t)) (update p a (commands p (coded p (table l)) y t)) := by
  simp only [RepresentsState,move,values,List.map_flatMap,flatten]
  rw [List.flatMap_def]
  congr 1
  apply map_range_ofFn
  intro v
  simp only [dataAt_fin,hy.command ht,List.map_map,Function.comp_def,val_subst,
    List.map_append,val_const]
  rw [show List.map (fun f => polyValue f x) (block p (u,v.val)) = _ from ha.block v]
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn]
    rfl
  intro i hi _
  rw [List.getElem_map,List.getElem_ofFn]
  rfl

theorem sat_step (hy : Records h n y) (ht : t < n) (l : List ℕ) (r : Poly)
    (ha : RepresentsState x u a) (hb : RepresentsState x w b) :
    Sat x (stepD (p,l,h) (r,u,t,w)) ↔
      (∀ v, Reading p v (a v) (y t v)) ∧
      InCube p (polyValue r x) (update p a (commands p (coded p (table l)) y t)) b := by
  rw [stepD,sat_and,sat_read hy ht l ha,sat_cube _ (move_correct hy ht l ha) hb]

theorem sat_depth {o : ℕ} (ha : RepresentsState x (stateVars p o) a) :
    Sat x (depthD p o) ↔ AtDepth p a := by
  rw [depthD,sat_all_state,AtDepth]
  apply forall_congr'
  intro b
  rw [sat_imp,sat_cube _ (state_after b ha) (state_head b x),val_const,(state_head b x).goal]

end Effective

end Attainable
end
