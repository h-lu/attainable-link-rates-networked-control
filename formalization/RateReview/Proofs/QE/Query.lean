module

public import RateReview.Proofs.QE.Division

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


abbrev USystem := Tests UP

def minusOneU := negU oneU

def expandU (L : USystem) := expansion oneU minusOneU mulU L

def sumC (p : UP) (l : List UP) : Cases ℤ :=
  l.foldr (fun q t => bindC (indexC p (mulU (derivU p) q)) fun a =>
    bindC t fun b => out (a+b)) (out 0)

def rootC (p : UP) (L : USystem) : Cases Bool :=
  bindC (sumC p (expandU L)) fun z => out (decide (0 < z))

def prodC (L : USystem) : Cases UP :=
  L.foldr (fun t a => bindC (infoC t.1) fun u =>
    bindC a fun b => out (if u.2 = 0 then b else mulU t.1 b)) (out oneU)

def tailC (L : USystem) : Cases (Bool × Bool) :=
  L.foldr (fun t a => bindC (infoC t.1) fun u =>
    bindC a fun b => out (decide (u.2 = t.2 ∧ b.1 = true),decide (lower u = t.2 ∧ b.2 = true)))
    (out (true,true))

def existsC (L : USystem) : Cases Bool :=
  bindC (tailC L) fun s => bindC (prodC L) fun p =>
    bindC (rootC p L) fun r => bindC (rootC (derivU p) L) fun d =>
      out (decide (s.1 = true ∨ s.2 = true ∨ r = true ∨ d = true))

@[fun_prop] theorem pr_testTerms : Primrec (testTerms oneU minusOneU mulU) := by
  unfold testTerms
  fun_prop

@[fun_prop] theorem pr_crossTerms :
    Primrec (fun p : List UP × List UP => crossTerms mulU p.1 p.2) := by
  unfold crossTerms
  fun_prop

@[fun_prop] theorem pr_expandU : Primrec expandU := by
  unfold expandU expansion
  fun_prop

@[fun_prop] theorem pr_sumC : Primrec (fun t : UP × List UP => sumC t.1 t.2) := by
  unfold sumC
  fun_prop

@[fun_prop] theorem pr_rootC : Primrec (fun t : UP × USystem => rootC t.1 t.2) := by
  unfold rootC
  fun_prop

@[fun_prop] theorem pr_prodC : Primrec prodC := by
  unfold prodC
  fun_prop

@[fun_prop] theorem pr_tailC : Primrec tailC := by
  unfold tailC
  fun_prop

@[fun_prop] theorem pr_existsC : Primrec existsC := by
  unfold existsC
  fun_prop

variable (x : List ℝ)

theorem runs_sum (p : UP) (l : List UP) :
    Runs x (sumC p l)
      (l.map (fun q => index (readU x p) (derivative (readU x p) * readU x q))).sum := by
  induction l with
  | nil => exact runs_out _ _
  | cons a l ih =>
    unfold sumC at *
    rw [List.foldr_cons,List.map_cons,List.sum_cons]
    apply (runs_index _ _ _).bind
    apply ih.bind
    simp only [read_mul,read_deriv]
    exact runs_out _ _

theorem runs_root (p : UP) (L : USystem) :
    Runs x (rootC p L) (decide (atRoot L (readU x) (readU x p))) := by
  unfold rootC
  apply (runs_sum _ _ _).bind
  have he := count_pos (read_one x) (show readU x minusOneU = -1 by simp [minusOneU])
    (read_mul x) (readU x p) L
  simp only [expandU,he]
  exact runs_out _ _

theorem runs_prod (L : USystem) :
    ∃ p, Runs x (prodC L) p ∧ readU x p ≠ 0 ∧ covers L (readU x) (readU x p) := by
  induction L with
  | nil => exact ⟨oneU,runs_out _ _,by simp,by simp [covers]⟩
  | cons t L ih =>
    obtain ⟨p,hp,hne,hcov⟩ := ih
    let r := if (info (readU x t.1)).2 = 0 then p else mulU t.1 p
    have hr : Runs x (prodC (t :: L)) r := by
      unfold prodC at *
      rw [List.foldr_cons]
      apply (runs_info _ _).bind
      apply hp.bind
      exact runs_out _ _
    refine ⟨r,hr,?_,?_⟩
    · simp [r]
      split_ifs with he <;> simp [hne,he]
    · intro u hu y hy
      obtain ⟨hn,he⟩ := mem_zeros.mp hy
      by_cases hz : readU x t.1 = 0
      · have heq : r = p := by simp [r,hz]
        rw [heq]
        rcases List.mem_cons.mp hu with rfl | hm
        · contradiction
        exact hcov _ hm hy
      have heq : r = mulU t.1 p := by simp [r,hz]
      rw [heq,read_mul,mem_zeros,eval_mul]
      refine ⟨mul_ne_zero hz hne,?_⟩
      rcases List.mem_cons.mp hu with rfl | hm
      · rw [he,zero_mul]
      · rw [(mem_zeros.mp (hcov _ hm hy)).2,mul_zero]

theorem runs_tail (L : USystem) :
    Runs x (tailC L)
      (decide (checks L fun i => topSign (readU x i)),
       decide (checks L fun i => botSign (readU x i))) := by
  induction L with
  | nil =>
    simp only [checks,List.not_mem_nil,false_implies,implies_true,decide_true]
    exact runs_out _ _
  | cons t L ih =>
    unfold tailC at *
    rw [List.foldr_cons]
    apply (runs_info _ _).bind
    apply ih.bind
    simp only [info_lower,checks,List.forall_mem_cons]
    convert runs_out _ _ using 1
    simp [info]

theorem runs_exists (L : USystem) :
    Runs x (existsC L) (decide (∃ y, atPoint L (readU x) y)) := by
  obtain ⟨p,hp,_,hcov⟩ := runs_prod x L
  unfold existsC
  apply (runs_tail _ _).bind
  apply hp.bind
  apply (runs_root _ _ _).bind
  apply (runs_root _ _ _).bind
  simp only [decide_eq_true_eq,read_deriv,sampling hcov]
  exact runs_out _ _

end Attainable.QE
end
