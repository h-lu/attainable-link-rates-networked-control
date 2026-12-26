module

public import RateReview.Proofs.PR
public import RateReview.Proofs.QE.Counts
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


def den (a : Fraction) : ℕ := a.2 + 1
def negF (a : Fraction) : Fraction := (-a.1,a.2)
def addF (a b : Fraction) : Fraction :=
  (a.1 * den b + b.1 * den a,den a * den b - 1)
def mulF (a b : Fraction) : Fraction := (a.1 * b.1,den a * den b - 1)

@[fun_prop] theorem pr_den : Primrec den := by
  unfold den
  fun_prop

@[fun_prop] theorem pr_negF : Primrec negF := by
  unfold negF
  fun_prop

@[fun_prop] theorem pr_addF : Primrec (fun t : Fraction × Fraction => addF t.1 t.2) := by
  unfold addF
  fun_prop

@[fun_prop] theorem pr_mulF : Primrec (fun t : Fraction × Fraction => mulF t.1 t.2) := by
  unfold mulF
  fun_prop

theorem den_succ (a b : Fraction) : den a * den b - 1 + 1 = den a * den b :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem rat_den (a : Fraction) : rat a = (a.1 : ℚ) / den a := by simp [rat,den]

@[simp] theorem rat_negF (a : Fraction) : rat (negF a) = -rat a := by simp [negF,rat,neg_div]

@[simp] theorem rat_addF (a b : Fraction) : rat (addF a b) = rat a + rat b := by
  rw [rat_den,rat_den a,rat_den b,show den (addF a b) = _ from den_succ a b]
  dsimp [addF,den]
  push_cast
  field_simp

@[simp] theorem rat_mulF (a b : Fraction) : rat (mulF a b) = rat a * rat b := by
  rw [rat_den,rat_den a,rat_den b,show den (mulF a b) = _ from den_succ a b]
  dsimp [mulF]
  push_cast
  rw [div_mul_div_comm]

def constS (a : Fraction) : Poly := [(a,[])]
def varS (n : ℕ) : Poly := [((1,0),[n])]
def negS (f : Poly) : Poly := f.map fun t => (negF t.1,t.2)
def subS (f g : Poly) : Poly := f ++ negS g
def mulS (f g : Poly) : Poly :=
  f.flatMap fun s => g.map fun t => (mulF s.1 t.1,s.2 ++ t.2)

@[fun_prop] theorem pr_constS : Primrec constS := by
  unfold constS
  fun_prop

@[fun_prop] theorem pr_varS : Primrec varS := by
  unfold varS
  fun_prop

@[fun_prop] theorem pr_negS : Primrec negS := by
  unfold negS
  fun_prop

@[fun_prop] theorem pr_subS : Primrec (fun t : Poly × Poly => subS t.1 t.2) := by
  unfold subS
  fun_prop

@[fun_prop] theorem pr_mulS : Primrec (fun t : Poly × Poly => mulS t.1 t.2) := by
  unfold mulS
  fun_prop

variable (x : List ℝ)

@[simp] theorem val_nil : polyValue [] x = 0 := by simp [polyValue]

@[simp] theorem val_const (a : Fraction) : polyValue (constS a) x = rat a :=
  by simp [polyValue,constS]

@[simp] theorem val_var (i : ℕ) : polyValue (varS i) x = x.getD i 0 :=
  by simp [polyValue,varS,rat]

@[simp] theorem val_cons (t : Fraction × List ℕ) (f : Poly) :
    polyValue (t::f) x = (rat t.1 : ℝ) * (t.2.map fun i => x.getD i 0).prod + polyValue f x :=
  by simp [polyValue]

@[simp] theorem val_append (f g : Poly) :
    polyValue (f ++ g) x = polyValue f x + polyValue g x := by simp [polyValue]

@[simp] theorem val_neg (f : Poly) : polyValue (negS f) x = -polyValue f x := by
  induction f with
  | nil => simp [negS]
  | cons t f ih =>
    unfold negS at *
    rw [List.map_cons,val_cons,val_cons,ih]
    simp [neg_mul,add_comm]

@[simp] theorem val_sub (f g : Poly) : polyValue (subS f g) x = polyValue f x - polyValue g x :=
  by simp [subS,sub_eq_add_neg]

@[simp] theorem val_mul (f g : Poly) : polyValue (mulS f g) x = polyValue f x * polyValue g x := by
  induction f with
  | nil => simp [mulS]
  | cons t f ih =>
    unfold mulS at *
    rw [List.flatMap_cons,val_append,val_cons,ih,add_mul]
    congr 1
    clear ih
    induction g with
    | nil => simp
    | cons s g ih =>
      rw [List.map_cons,val_cons,val_cons,ih]
      simp only [List.map_append,List.prod_append,rat_mulF,Rat.cast_mul]
      ring

def prodS (l : List Poly) := l.foldr mulS (constS (1,0))
def sumS (l : List Poly) := l.foldr (· ++ ·) []
def substS (f : Poly) (l : List Poly) : Poly :=
  sumS (f.map fun t => mulS (constS t.1) (prodS (t.2.map fun i => l.getD i [])))

@[fun_prop] theorem pr_prodS : Primrec prodS := by
  unfold prodS
  fun_prop

@[fun_prop] theorem pr_sumS : Primrec sumS := by
  unfold sumS
  fun_prop

@[fun_prop] theorem pr_substS : Primrec (fun t : Poly × List Poly => substS t.1 t.2) := by
  unfold substS
  fun_prop

@[simp] theorem val_prod (l : List Poly) :
    polyValue (prodS l) x = (l.map (fun f => polyValue f x)).prod := by
  induction l <;> simp_all [prodS,rat]

@[simp] theorem val_sum (l : List Poly) :
    polyValue (sumS l) x = (l.map (fun f => polyValue f x)).sum := by
  induction l <;> simp_all [sumS]

theorem getD_map {α β : Type} (l : List α) (i : ℕ) (a : α) (b : β) (f : α → β)
    (h : f a = b) : f (l.getD i a) = (l.map f).getD i b := by
  simp only [List.getD,List.getElem?_map]
  cases l[i]? <;> simp [h]

@[simp] theorem val_subst (f : Poly) (l : List Poly) :
    polyValue (substS f l) x = polyValue f (l.map fun p => polyValue p x) := by
  simp only [substS,val_sum,List.map_map,Function.comp_def,val_mul,val_const,val_prod]
  unfold polyValue
  congr 1
  apply List.map_congr_left
  intro t _
  congr 2
  apply List.map_congr_left
  intro i _
  exact getD_map l i [] 0 (fun p => polyValue p x) (val_nil _)


/-- Constant term, keeping denominators positive even for unreduced codes. -/
def ground (f : Poly) : Fraction :=
  f.foldr (fun t a => if t.2 = [] then addF t.1 a else a) (0,0)

def signInt (z : ℤ) : ℤ := if z = 0 then 0 else if 0 < z then 1 else -1

@[fun_prop] theorem pr_ground : Primrec ground := by
  unfold ground
  fun_prop

@[fun_prop] theorem pr_signInt : Primrec signInt := by
  unfold signInt
  fun_prop

theorem ground_eq (f : Poly) : (rat (ground f) : ℝ) = polyValue f [] := by
  induction f with
  | nil => simp [ground,rat]
  | cons t f ih =>
    unfold ground at *
    rcases t with ⟨a,(_ | ⟨i,l⟩)⟩ <;> simp [ih,List.getD]

theorem sign_fraction (a : Fraction) : (sign (rat a : ℝ) : ℤ) = signInt a.1 := by
  unfold signInt rat
  push_cast
  have h : 0 < (a.2 : ℝ) + 1 := by positivity
  rw [div_eq_mul_inv,sign_mul,sign_pos (inv_pos.mpr h),mul_one]
  rcases lt_trichotomy a.1 0 with h | h | h
  · rw [sign_neg (by exact_mod_cast h)]
    simp [h.ne,h.not_gt]
  · simp [h]
  · rw [sign_pos (by exact_mod_cast h)]
    simp [h,h.ne']

end Attainable.QE
end

