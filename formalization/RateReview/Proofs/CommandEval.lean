module

public import RateReview.Proofs.Requests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


abbrev Trial := Plant × List ℕ × ReadHistory

def timeAt (p : Plant) (u : List ℕ × ℕ × ℕ) :=
  clip (p.peaks.getD u.2.1 0) (table u.1 (timeKey u.2.1 u.2.2))

def letterAt (z : Trial) (u : ℕ × ℕ) :=
  let a := (z.1.links.getD u.1 (0,0)).1
  let h := initial (fun i => (z.2.2.getD i []).getD a 0) (u.2+1)
  clip (timeAt z.1 (z.2.1,u.1,u.2)) (table z.2.1 (sendKey u.1 h))

def mailAt (z : Trial) (u : ℕ × ℕ) :=
  (List.range z.1.links.length).map fun e =>
    if (z.1.links.getD e (0,0)).2 = u.1 then letterAt z (e,u.2) else 0

def commandAt (z : Trial) (u : ℕ × ℕ) :=
  min ((dataAt z.1 u.1).1.length - 1)
    (table z.2.1 (actKey u.1 (initial (fun i => mailAt z (u.1,i)) (u.2+1))))

@[fun_prop] theorem pr_timeAt : Primrec (fun t : Plant × List ℕ × ℕ × ℕ => timeAt t.1 t.2) := by
  unfold timeAt
  fun_prop

@[fun_prop] theorem pr_letterAt : Primrec (fun t : Trial × ℕ × ℕ => letterAt t.1 t.2) := by
  unfold letterAt
  fun_prop

@[fun_prop] theorem pr_mailAt : Primrec (fun t : Trial × ℕ × ℕ => mailAt t.1 t.2) := by
  unfold mailAt
  fun_prop

@[fun_prop] theorem pr_commandAt : Primrec (fun t : Trial × ℕ × ℕ => commandAt t.1 t.2) := by
  unfold commandAt
  fun_prop

variable {p : Plant} {n t : ℕ} {h : ReadHistory} {y : ℕ → Vertex p → ℕ}

def Records (h : ReadHistory) (n : ℕ) (y : ℕ → Vertex p → ℕ) :=
  ∀ i < n, h.getD i [] = List.ofFn (y i)

theorem records_initial (n : ℕ) (y : ℕ → Vertex p → ℕ) :
    Records (initial (fun i => List.ofFn (y i)) n) n y := fun _ hi => getD_initial hi _

theorem records_surj (hh : h ∈ histories p n) : ∃ y : ℕ → Vertex p → ℕ, Records h n y := by
  refine ⟨fun t v => (h.getD t []).getD v.val 0,?_⟩
  intro i hi
  obtain ⟨he,hm⟩ := mem_words.mp hh
  have hi' : i < h.length := by omega
  have hl := (mem_words.mp (hm _ (List.getElem_mem hi'))).1
  dsimp only
  rw [List.getD_eq_getElem _ _ hi']
  obtain ⟨f,hf⟩ := ofFn_surj h[i] hl
  rw [← hf]
  congr 1
  exact funext fun v => (getD_ofFn f 0 v).symm

theorem time_eq (p : Plant) (l : List ℕ) (e : Edge p) (t : ℕ) :
    timeAt p (l,e.val,t) = (coded p (table l)).clock e t := rfl

theorem Records.letter (hy : Records h n y) (ht : t < n) (l : List ℕ) (e : Edge p) :
    letterAt (p,l,h) (e.val,t) = letters p (coded p (table l)) y t e := by
  simp only [letterAt,getD_fin,timeAt,letters,coded,length_initial,Nat.add_sub_cancel,peak]
  congr 3
  apply initial_congr
  intro i hi
  rw [hy i (by omega)]

theorem Records.mail (hy : Records h n y) (ht : t < n) (l : List ℕ) (v : Vertex p) :
    mailAt (p,l,h) (v.val,t) = List.ofFn (fun e : Edge p => if (p.links.get e).2 = v.val
      then letters p (coded p (table l)) y t e else 0) := by
  apply map_range_ofFn
  intro e
  simp only [getD_fin,hy.letter ht]

theorem Records.command (hy : Records h n y) (ht : t < n) (l : List ℕ) (v : Vertex p) :
    commandAt (p,l,h) (v.val,t) = commands p (coded p (table l)) y t v := by
  simp only [commandAt,dataAt_fin,commands,coded,actions,written,map_initial]
  congr 3
  apply initial_congr
  intro i hi
  exact hy.mail (by omega) l v

end Effective

end Attainable
end
