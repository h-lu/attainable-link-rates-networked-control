module

public import RateReview.Proofs.QE.Sparse

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


/-- Coefficients from low to high, with the other variables as parameters.
The list may have trailing zeros, including after specialization. -/
abbrev UP := List Poly

def readU (x : List ℝ) (p : UP) : RP :=
  p.foldr (fun a y => C (polyValue a x) + X*y) 0

def addU (p q : UP) : UP :=
  (List.range (p.length + q.length)).map fun n => p.getD n [] ++ q.getD n []

def negU (p : UP) : UP := p.map negS

def scaleU (f : Poly) (p : UP) : UP := p.map (mulS f)

def mulU (p q : UP) : UP := p.foldr (fun f t => addU (scaleU f q) ([] :: t)) []

def shiftU (n : ℕ) (p : UP) : UP := List.replicate n [] ++ p

def derivU (p : UP) : UP := (List.range p.length).map fun n =>
  mulS (constS ((n+1 : ℕ),0)) (p.getD (n+1) [])

def oneU : UP := [constS (1,0)]

def varU (i : ℕ) : UP := if i = 0 then [[],constS (1,0)] else [varS (i-1)]

def liftU (f : Poly) : UP := f.foldr (fun t a =>
  addU (t.2.foldr (fun i b => mulU (varU i) b) [constS t.1]) a) []

@[fun_prop] theorem pr_replicate {α : Type} [Primcodable α] :
    Primrec (fun z : ℕ × α => List.replicate z.1 z.2) := by
  refine (show Primrec (fun z : ℕ × α => (List.range z.1).map fun _ => z.2) by fun_prop).of_eq ?_
  intro z
  simp

@[fun_prop] theorem pr_addU : Primrec (fun t : UP × UP => addU t.1 t.2) := by
  unfold addU
  fun_prop

@[fun_prop] theorem pr_negU : Primrec negU := by
  unfold negU
  fun_prop

@[fun_prop] theorem pr_scaleU : Primrec (fun t : Poly × UP => scaleU t.1 t.2) := by
  unfold scaleU
  fun_prop

@[fun_prop] theorem pr_mulU : Primrec (fun t : UP × UP => mulU t.1 t.2) := by
  unfold mulU
  fun_prop

@[fun_prop] theorem pr_shiftU : Primrec (fun t : ℕ × UP => shiftU t.1 t.2) := by
  unfold shiftU
  fun_prop

@[fun_prop] theorem pr_derivU : Primrec derivU := by
  unfold derivU
  fun_prop

@[fun_prop] theorem pr_varU : Primrec varU := by
  unfold varU
  fun_prop

@[fun_prop] theorem pr_liftU : Primrec liftU := by
  unfold liftU
  fun_prop

variable (x : List ℝ)

@[simp] theorem read_nil : readU x [] = 0 := rfl
@[simp] theorem read_cons (a : Poly) (p : UP) :
    readU x (a :: p) = C (polyValue a x) + X * readU x p := rfl

@[simp] theorem read_one : readU x oneU = 1 := by simp [oneU,rat]

theorem read_coeff (p : UP) (n : ℕ) :
    (readU x p).coeff n = polyValue (p.getD n []) x := by
  induction p generalizing n with
  | nil => simp [List.getD]
  | cons a p ih =>
    cases n <;> simp [coeff_C,coeff_X_mul,ih]

theorem read_coeff_large (p : UP) {n : ℕ} (hn : p.length ≤ n) :
    (readU x p).coeff n = 0 := by rw [read_coeff,List.getD_eq_default _ _ hn,val_nil]

theorem read_degree (p : UP) (hp : readU x p ≠ 0) : (readU x p).natDegree < p.length := by
  by_contra! h
  exact leadingCoeff_ne_zero.mpr hp (read_coeff_large x p h)

theorem get_range {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by simp [List.getD,List.getElem?_range hi]

@[simp] theorem read_add (p q : UP) : readU x (addU p q) = readU x p + readU x q := by
  ext n
  rw [coeff_add]
  by_cases hn : n < p.length + q.length
  · rw [read_coeff,addU,get_range _ _ _ hn,val_append,read_coeff,read_coeff]
  · rw [read_coeff_large _ _ (by simp [addU]; omega),read_coeff_large _ p (by omega),
      read_coeff_large _ q (by omega),zero_add]

@[simp] theorem read_neg (p : UP) : readU x (negU p) = -readU x p := by
  induction p <;> simp_all [negU]; ring

@[simp] theorem read_scale (f : Poly) (p : UP) :
    readU x (scaleU f p) = C (polyValue f x) * readU x p := by
  induction p <;> simp_all [scaleU]; ring

@[simp] theorem read_mul (p q : UP) : readU x (mulU p q) = readU x p * readU x q := by
  induction p <;> simp_all [mulU]; ring

@[simp] theorem read_shift (n : ℕ) (p : UP) : readU x (shiftU n p) = X^n * readU x p := by
  induction n <;> simp_all [shiftU,List.replicate_succ,pow_succ']; ring

@[simp] theorem read_deriv (p : UP) : readU x (derivU p) = derivative (readU x p) := by
  ext n
  rw [coeff_derivative]
  by_cases hn : n < p.length
  · rw [read_coeff,derivU,get_range _ _ _ hn,read_coeff,val_mul,val_const]
    simp [rat,mul_comm]
  · rw [read_coeff_large _ _ (by simp [derivU]; omega),read_coeff_large _ p (by omega),zero_mul]

@[simp] theorem eval_var (y : ℝ) (i : ℕ) :
    (readU x (varU i)).eval y = (y :: x).getD i 0 := by
  cases i <;> simp [varU,rat]

theorem eval_term (y : ℝ) (a : Fraction) (l : List ℕ) :
    (readU x (l.foldr (fun i b => mulU (varU i) b) [constS a])).eval y =
      (rat a : ℝ) * (l.map fun i => (y::x).getD i 0).prod := by
  induction l <;> simp_all [eval_mul]; ring

theorem eval_lift (y : ℝ) (f : Poly) : (readU x (liftU f)).eval y = polyValue f (y :: x) := by
  induction f <;> simp_all [liftU,eval_add,eval_term]

end Attainable.QE
end
