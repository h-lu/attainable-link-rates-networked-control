module

public import RateReview.Proofs.QE.Pseudo

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


/-- Current denominator and numerator, additive offset, and orientation. -/
abbrev Work := UP × UP × ℤ × ℤ

def nextWork (z : Work × Info × Info) : Work :=
  let (w,u,v) := z
  let (p,q,a,s) := w
  if u.2 = 0 ∨ v.2 = 0 then w else
  if u.1 ≤ v.1 then (p,cancelU (p,q,u.1,v.1),a,s)
  else (q,p,a + s*edgeDiff u v,-s)

def stepC (w : Work) : Cases Work :=
  bindC (infoC w.1) fun u => bindC (infoC w.2.1) fun v => out (nextWork (w,u,v))

def indexC (p q : UP) : Cases ℤ :=
  bindC ((fun t => bindC t stepC)^[2*(p.length+q.length)+2] (out (p,q,0,1))) fun w =>
    out w.2.2.1

@[fun_prop] theorem pr_nextWork : Primrec nextWork := by
  unfold nextWork
  fun_prop

@[fun_prop] theorem pr_stepC : Primrec stepC := by unfold stepC; fun_prop

@[fun_prop] theorem pr_indexC : Primrec (fun t : UP × UP => indexC t.1 t.2) := by
  unfold indexC
  fun_prop

variable (x : List ℝ)

def step (w : Work) : Work := nextWork (w,info (readU x w.1),info (readU x w.2.1))

theorem runs_step (w : Work) : Runs x (stepC w) (step x w) := by
  unfold stepC
  apply (runs_info _ _).bind
  apply (runs_info _ _).bind
  exact runs_out _ _

def result (w : Work) := w.2.2.1 + w.2.2.2 * index (readU x w.1) (readU x w.2.1)

def fuel (w : Work) :=
  let p := readU x w.1
  let q := readU x w.2.1
  if p = 0 ∨ q = 0 then 0 else
    2*(p.natDegree+q.natDegree) + (if p.natDegree ≤ q.natDegree then 1 else 2)

theorem result_step (w : Work) : result x (step x w) = result x w := by
  rcases w with ⟨p,q,a,s⟩
  simp only [step,nextWork,info_zero,info_degree,info_boundary]
  split
  · rfl
  next hn =>
    obtain ⟨hp,hq⟩ := not_or.mp hn
    split
    · simp only [result,read_cancel,index_cancel hp]
    · simp only [result,← index_swap hp hq]
      ring

theorem fuel_step (w : Work) :
    fuel x (step x w) < fuel x w ∨ (step x w = w ∧ result x w = w.2.2.1) := by
  rcases w with ⟨p,q,a,s⟩
  simp only [step,nextWork,info_zero,info_degree]
  split
  · next hz =>
      right
      refine ⟨rfl,?_⟩
      rcases hz with h | h <;> simp [result,h]
  next hn =>
    obtain ⟨hp,hq⟩ := not_or.mp hn
    left
    by_cases hd : (readU x p).natDegree ≤ (readU x q).natDegree
    · simp only [fuel,hp,hq,read_cancel,false_or,ite_false,hd,ite_true]
      by_cases he : cancelP (readU x p) (readU x q) = 0
      · simp [he]
      have hlt := degree_cancel hp hq hd he
      split_ifs <;> omega
    · simp only [hd,fuel,hp,hq,false_or,ite_false]
      split_ifs <;> omega

theorem index_bounded (n : ℕ) (w : Work) (h : fuel x w ≤ n) :
    ((step x)^[n] w).2.2.1 = result x w := by
  induction n generalizing w with
  | zero =>
    rcases fuel_step x w with h' | ⟨_,h'⟩
    · omega
    exact h'.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases fuel_step x w with h' | ⟨he,h'⟩
    · exact (ih (step x w) (by omega)).trans (result_step _ _)
    rw [he,Function.iterate_fixed he,h']

theorem runs_index (p q : UP) :
    Runs x (indexC p q) (index (readU x p) (readU x q)) := by
  unfold indexC
  apply (Runs.iterate (runs_step x) (runs_out x (p,q,0,1)) _).bind
  have hb : fuel x (p,q,0,1) ≤ 2*(p.length+q.length)+2 := by
    simp only [fuel]
    split
    · omega
    next hn =>
      obtain ⟨hp,hq⟩ := not_or.mp hn
      have := read_degree x p hp
      have := read_degree x q hq
      split <;> omega
  rw [index_bounded x _ _ hb]
  simp only [result,one_mul,zero_add]
  exact runs_out _ _

end Attainable.QE
end
