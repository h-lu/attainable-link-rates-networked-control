module

public import RateReview.Proofs.Speed.Matrix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

def depth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => depth q + 1
  | .branch _ q r => max (depth q) (depth r)
  | .goto _ | .halt => 0

abbrev Stacks (Γ : K → Type) := ∀ i, List (Γ i)

def concat (s t : Stacks Γ) : Stacks Γ := fun i => s i ++ t i

def extra (q : Cfg Γ Λ σ) (t : Stacks Γ) := { q with stk := concat q.stk t }

def Covers (s t : Stacks Γ) (n : ℕ) := ∀ i, n ≤ (s i).length ∨ t i = []

variable {s t : Stacks Γ} {m n : ℕ}

omit [DecidableEq K] in
theorem Covers.smaller (h : Covers s t n) (hm : m ≤ n) : Covers s t m :=
  fun i => (h i).imp_left (hm.trans ·)

theorem change_stack (s t : Stacks Γ) (k) (v : List (Γ k)) :
    Function.update (concat s t) k (v ++ t k) = concat (Function.update s k v) t := by
  funext i
  by_cases hi : i=k
  · subst i; simp [concat]
  simp [concat,hi]

omit [DecidableEq K] in
theorem peek_at {k} (h : Covers s t (n+1)) :
    (concat s t k).head? = (s k).head? ∧
    (concat s t k).tail = (s k).tail ++ t k := by
  rcases h k with he|he
  · unfold concat
    cases hf : s k <;> simp_all
  simp [concat,he]

theorem local_step (q : Stmt Γ Λ σ) (x : σ) (h : Covers s t (depth q)) :
    stepAux q x (concat s t) = extra (stepAux q x s) t := by
  induction q generalizing x s with
  | push k a q ih =>
    rw [stepAux,stepAux,show a x :: concat s t k = (a x :: s k) ++ t k from rfl,change_stack]
    apply ih
    intro i
    by_cases hi : i=k
    · subst i
      simp only [Function.update_self,List.length_cons]
      exact (h k).imp_left (fun h => Nat.le_succ_of_le (Nat.le_of_succ_le h))
    simp only [Function.update_of_ne hi]
    exact h.smaller (Nat.le_succ _) i
  | peek k f q ih =>
    rw [stepAux,stepAux,(peek_at h).1]
    exact ih _ (h.smaller (Nat.le_succ _))
  | pop k f q ih =>
    rw [stepAux,stepAux,(peek_at h).1,(peek_at h).2,change_stack]
    apply ih
    intro i
    by_cases hi : i=k
    · subst i
      simp only [Function.update_self,List.length_tail]
      exact (h k).imp_left (fun hh => by rw [depth] at hh; omega)
    rw [Function.update_of_ne hi]
    exact h.smaller (Nat.le_succ _) i
  | load a q ih => exact ih _ (h.smaller (Nat.le_succ _))
  | branch f q r hq hr =>
    cases he : f x
    · simpa only [stepAux,he,Bool.cond_false] using hr x (h.smaller (le_max_right ..))
    simpa only [stepAux,he,Bool.cond_true] using hq x (h.smaller (le_max_left ..))
  | _ => rfl

theorem growth (q : Stmt Γ Λ σ) (x : σ) (s : Stacks Γ) (i : K) :
    ((stepAux q x s).stk i).length ≤ (s i).length + depth q := by
  induction q generalizing x s with
  | push k a q ih =>
    rw [stepAux,depth]
    apply (ih _ _).trans
    by_cases hi : i=k
    · subst i; simp; omega
    rw [Function.update_of_ne hi]; omega
  | peek k f q ih => exact (ih _ _).trans (Nat.le_succ _)
  | pop k f q ih =>
    rw [stepAux,depth]
    apply (ih _ _).trans
    by_cases hi : i=k
    · subst i; rw [Function.update_self,List.length_tail]; omega
    rw [Function.update_of_ne hi]; omega
  | load a q ih => exact (ih _ _).trans (Nat.le_succ _)
  | branch f q r hq hr =>
    rw [stepAux,depth]
    cases f x
    · exact (hr _ _).trans (Nat.add_le_add_left (le_max_right ..) _)
    exact (hq _ _).trans (Nat.add_le_add_left (le_max_left ..) _)
  | _ => exact le_rfl

end Speed

end Attainable
end
