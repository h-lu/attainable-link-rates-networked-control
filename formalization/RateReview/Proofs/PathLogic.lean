module

public import RateReview.Proofs.Moves

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


variable {p : Plant}

def pathList (x : ℕ → State p) : ℕ → List ℝ
  | 0 => []
  | n+1 => flatten p (x 0) ++ pathList (fun t => x (t+1)) n

theorem path_length (x : ℕ → State p) (n : ℕ) : (pathList x n).length = n*width p := by
  induction n generalizing x with
  | zero => simp [pathList]
  | succ n ih =>
    rw [pathList,List.length_append,width_flatten,ih,Nat.succ_mul,Nat.add_comm]

theorem path_surj (p : Plant) (n : ℕ) {l : List ℝ} (hl : l.length = n * width p) :
    ∃ x : ℕ → State p, pathList x n = l := by
  induction n generalizing l with
  | zero =>
    simp at hl
    exact ⟨0,hl.symm⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨a,ha⟩ := flatten_surj p (l.take (width p)) (by rw [List.length_take]; omega)
    obtain ⟨x,hx⟩ := ih (l := l.drop (width p)) (by rw [List.length_drop]; omega)
    let y : ℕ → State p := fun i => Nat.casesOn i a x
    refine ⟨y,?_⟩
    change flatten p a ++ pathList x n = l
    rw [ha,hx,List.take_append_drop]

theorem path_slot (x : ℕ → State p) (u : List ℝ) {t n : ℕ} (h : t < n) :
    RepresentsState (pathList x n ++ u) (stateVars p (t * width p)) (x t) := by
  induction n generalizing t x with
  | zero => omega
  | succ n ih =>
    rw [pathList,List.append_assoc]
    cases t with
    | zero =>
      rw [Nat.zero_mul]
      exact state_head _ _
    | succ t =>
      rw [Nat.succ_mul,Nat.add_comm]
      exact state_after _ (ih (fun t => x (t+1)) (Nat.lt_of_succ_lt_succ h))

theorem path_scalar (x : ℕ → State p) (n : ℕ) (u : List ℝ) :
    polyValue (varS (n*width p)) (pathList x n ++ u) = u.getD 0 0 := by
  rw [val_var,List.getD_append_right _ _ _ _ (path_length _ _).le,path_length,Nat.sub_self]

theorem sat_all_path (p : Plant) (n : ℕ) (u : List ℝ) (d : DNF) :
    Sat u (allN (n*width p) d) ↔ ∀ x : ℕ → State p, Sat (pathList x n ++ u) d := by
  rw [sat_allN]
  refine ⟨fun h x => h _ (path_length _ _),fun h l hl => ?_⟩
  obtain ⟨x,rfl⟩ := path_surj p n hl
  exact h x

def trialD (z : Trial) (n : ℕ) : DNF :=
  let w := width z.1
  let r := varS ((n+1)*w)
  let state := fun i => stateVars z.1 (i*w)
  allN ((n+1)*w) (impD (goalD z.1 (state 0))
    (impD (everyD (List.range n) fun t =>
      stepD z (r,state t,t,state (t+1)))
      (everyD (List.range n) fun t => depthD z.1 ((t+1)*w))))

def safeD (p : Plant) (b : List ℕ × ℕ) : DNF :=
  everyD (histories p b.2) fun h => trialD (p,b.1,h) b.2

@[fun_prop] theorem pr_trialD : Primrec (fun t : Trial × ℕ => trialD t.1 t.2) := by
  dsimp only [trialD]
  fun_prop

@[fun_prop] theorem pr_safeD : Primrec (fun t : Plant × List ℕ × ℕ => safeD t.1 t.2) := by
  unfold safeD
  fun_prop

theorem sat_trial {n : ℕ} {h : ReadHistory} {y : ℕ → Vertex p → ℕ} (hy : Records h n y)
    (l : List ℕ) (u : List ℝ) :
    Sat u (trialD (p,l,h) n) ↔
    ∀ x : ℕ → State p, x 0 ∈ target p →
      (∀ t < n, (∀ v, Reading p v (x t v) (y t v)) ∧
        InCube p (u.getD 0 0) (update p (x t) (commands p (coded p (table l)) y t)) (x (t+1))) →
      ∀ t < n, AtDepth p (x (t+1)) := by
  unfold trialD
  rw [sat_all_path]
  apply forall_congr'
  intro x
  have hs := fun i (hi : i < n+1) => path_slot x u hi
  rw [sat_imp,(hs 0 (Nat.succ_pos _)).goal,sat_imp,sat_every,sat_every]
  simp only [List.mem_range]
  refine imp_congr_right fun _ => imp_congr ?_ ?_
  · refine forall_congr' fun t => imp_congr_right fun ht => ?_
    rw [sat_step hy ht _ _ (hs t (by omega)) (hs (t+1) (by omega)),path_scalar]
  · exact forall_congr' fun t => imp_congr_right fun ht =>
      sat_depth (hs (t+1) (by omega))

theorem sat_safe (p : Plant) (l : List ℕ) (n : ℕ) (u : List ℝ) :
    Sat u (safeD p (l,n)) ↔ SafeThrough p (coded p (table l)) (u.getD 0 0) n := by
  rw [safeD,sat_every]
  constructor
  · intro h x y hx hy
    have hm := reading_history (y := y) (x := x) (n := n) (fun t ht => (hy t ht).1)
    exact (sat_trial (records_initial n y) l u).mp (h _ hm) x hx hy
  · intro h a ha
    obtain ⟨y,hy⟩ := records_surj ha
    exact (sat_trial hy l u).mpr fun x => h x y

end Effective

end Attainable
end
