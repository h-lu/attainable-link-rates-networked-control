module

public import RateReview.Proofs.Codes

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def slots (o n : ℕ) : List Poly := (List.range n).map (fun i => varS (o+i))
def stateVars (p : Plant) (o : ℕ) := slots o (width p)
def slice (l : List Poly) (a : ℕ × ℕ) : List Poly :=
  (List.range a.2).map fun i => l.getD (a.1 + i) []
def block (p : Plant) (t : List Poly × ℕ) := slice t.1 (offset p t.2,sizeAt p t.2)
def goalD (p : Plant) (l : List Poly) : DNF := holdsD p.goal l
def cubeD (p : Plant) (u : Poly × List Poly × List Poly) : DNF :=
  everyD (List.range p.nodes.length) fun v =>
    everyD (List.range (sizeAt p v)) fun i =>
      absD (subS ((block p (u.2.2,v)).getD i []) ((block p (u.2.1,v)).getD i [])) u.1

@[fun_prop] theorem pr_slots : Primrec (fun t : ℕ × ℕ => slots t.1 t.2) := by
  unfold slots
  fun_prop

@[fun_prop] theorem pr_stateVars : Primrec (fun t : Plant × ℕ => stateVars t.1 t.2) := by
  unfold stateVars
  fun_prop

@[fun_prop] theorem pr_slice : Primrec (fun t : List Poly × ℕ × ℕ => slice t.1 t.2) := by
  unfold slice
  fun_prop

@[fun_prop] theorem pr_block : Primrec (fun t : Plant × List Poly × ℕ => block t.1 t.2) := by
  unfold block
  fun_prop

@[fun_prop] theorem pr_goalD : Primrec (fun t : Plant × List Poly => goalD t.1 t.2) := by
  unfold goalD
  fun_prop

@[fun_prop] theorem pr_cubeD : Primrec (fun t : Plant × Poly × List Poly × List Poly => cubeD t.1 t.2) := by
  unfold cubeD
  fun_prop


theorem values_getD (x : List ℝ) (l : List Poly) (i : ℕ) :
    polyValue (l.getD i []) x = (values x l).getD i 0 :=
  getD_map _ _ [] 0 (fun f => polyValue f x) (val_nil x)

theorem values_slots (l y : List ℝ) :
    values (l ++ y) (slots 0 l.length) = l := by
  simp only [values,slots,List.map_map,Function.comp_def,val_var,zero_add]
  exact (map_range_ofFn _ l.get fun i =>
    (List.getD_append _ _ _ _ i.isLt).trans (getD_fin _ _ _)).trans (List.ofFn_get l)

theorem values_skip (l y : List ℝ) (o n : ℕ) :
    values (l ++ y) (slots (l.length + o) n) = values y (slots o n) := by
  simp only [values,slots,List.map_map,Function.comp_def,val_var]
  apply List.map_congr_left
  intro i _
  rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]

variable {p : Plant} {x : List ℝ} {l k : List Poly} {a b : State p}

def RepresentsState (x : List ℝ) (l : List Poly) (z : State p) := values x l = flatten p z

theorem state_head (a : State p) (x : List ℝ) :
    RepresentsState (flatten p a ++ x) (stateVars p 0) a := by
  simpa only [RepresentsState,stateVars,width_flatten] using values_slots (flatten p a) x

theorem state_skip (u : List ℝ) {o : ℕ} (h : RepresentsState x (stateVars p o) a) :
    RepresentsState (u ++ x) (stateVars p (u.length+o)) a := by
  rw [RepresentsState,stateVars,values_skip]
  exact h

theorem RepresentsState.goal (h : RepresentsState x l a) :
    Sat x (goalD p l) ↔ a ∈ target p := by
  rw [goalD,sat_holds,show values x l = _ from h]; rfl

theorem RepresentsState.block (h : RepresentsState x l a) (v : Vertex p) :
    values x (Effective.block p (l,v.val)) = List.ofFn (a v) := by
  simp only [Effective.block,sizeAt_fin,slice,values,List.map_map,Function.comp_def]
  apply map_range_ofFn
  intro j
  rw [values_getD,show values x l = _ from h,getD_flatten]

theorem RepresentsState.get (h : RepresentsState x l a) (v : Vertex p) (j : Fin (dim p v)) :
    polyValue ((Effective.block p (l,v.val)).getD j.val []) x = a v j := by
  rw [values_getD,h.block,getD_ofFn]

theorem sat_cube (r : Poly) (ha : RepresentsState x l a) (hb : RepresentsState x k b) :
    Sat x (cubeD p (r,l,k)) ↔ InCube p (polyValue r x) a b := by
  simp only [cubeD,sat_every,sat_abs,val_sub,InCube]
  apply forall_range
  intro v
  rw [sizeAt_fin]
  apply forall_range
  intro j
  rw [hb.get,ha.get]

theorem sat_all_state (p : Plant) (x : List ℝ) (d : DNF) :
    Sat x (allN (width p) d) ↔ ∀ a : State p, Sat (flatten p a ++ x) d := by
  rw [sat_allN]
  refine ⟨fun h a => h _ (width_flatten _ _),fun h l hl => ?_⟩
  obtain ⟨a,rfl⟩ := flatten_surj p l hl
  exact h a

theorem sat_ex_state (p : Plant) (x : List ℝ) (d : DNF) :
    Sat x (exN (width p) d) ↔ ∃ a : State p, Sat (flatten p a ++ x) d := by
  rw [sat_exN]
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨a,rfl⟩ := flatten_surj p l hl
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,width_flatten p a,h⟩

theorem sat_all_vec (n : ℕ) (x : List ℝ) (d : DNF) :
    Sat x (allN n d) ↔ ∀ a : Vec n, Sat (List.ofFn a ++ x) d := by
  rw [sat_allN]
  refine ⟨fun h a => h _ (List.length_ofFn),fun h l hl => ?_⟩
  obtain ⟨a,rfl⟩ := ofFn_surj l hl
  exact h a

end Effective

end Attainable
end
