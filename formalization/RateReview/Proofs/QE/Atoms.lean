module

public import RateReview.Proofs.QE.Language

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


variable {α : Type}

def everyD (l : List α) (f : α → DNF) : DNF := l.foldr (fun a d => andD (f a) d) [[]]
def anyD (l : List α) (f : α → DNF) : DNF := l.flatMap f
def boolD (b : Bool) : DNF := if b = true then [[]] else []
def eqD (p q : Poly) : DNF := [[(subS p q,0)]]
def ltD (p q : Poly) : DNF := [[(subS q p,1)]]
def leD (p q : Poly) : DNF := notD (ltD q p)
def absD (p q : Poly) : DNF := andD (leD p q) (leD (negS p) q)
def holdsD (s : Formula) (l : List Poly) : DNF :=
  anyD s fun g => everyD g fun t =>
    if t.1 = 0 then leD [] (substS t.2 l) else ltD [] (substS t.2 l)

def values (x : List ℝ) (l : List Poly) : List ℝ := l.map fun p => polyValue p x

section
variable {β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] theorem pr_every {f : α → List β} {g : α → β → DNF}
    (hf : Primrec f) (hg : Primrec (fun z : α × β => g z.1 z.2)) :
    Primrec (fun a => everyD (f a) (g a)) := by unfold everyD; fun_prop

@[fun_prop] theorem pr_any {f : α → List β} {g : α → β → DNF}
    (hf : Primrec f) (hg : Primrec (fun z : α × β => g z.1 z.2)) :
    Primrec (fun a => anyD (f a) (g a)) := by unfold anyD; fun_prop

end

@[fun_prop] theorem pr_boolD : Primrec boolD := by
  unfold boolD
  fun_prop

@[fun_prop] theorem pr_eqD : Primrec (fun t : Poly × Poly => eqD t.1 t.2) := by
  unfold eqD
  fun_prop

@[fun_prop] theorem pr_ltD : Primrec (fun t : Poly × Poly => ltD t.1 t.2) := by
  unfold ltD
  fun_prop

@[fun_prop] theorem pr_leD : Primrec (fun t : Poly × Poly => leD t.1 t.2) := by
  unfold leD
  fun_prop

@[fun_prop] theorem pr_absD : Primrec (fun t : Poly × Poly => absD t.1 t.2) := by
  unfold absD
  fun_prop

@[fun_prop] theorem pr_holdsD : Primrec (fun t : Formula × List Poly => holdsD t.1 t.2) := by
  unfold holdsD
  fun_prop

variable (x : List ℝ)

@[simp] theorem sat_every (l : List α) (f : α → DNF) :
    Sat x (everyD l f) ↔ ∀ a ∈ l, Sat x (f a) := by
  induction l <;> simp_all [everyD]

@[simp] theorem sat_any (l : List α) (f : α → DNF) :
    Sat x (anyD l f) ↔ ∃ a ∈ l, Sat x (f a) := by
  induction l <;> simp_all [anyD]

@[simp] theorem sat_bool (b : Bool) : Sat x (boolD b) ↔ b = true := by cases b <;> simp [boolD]

@[simp] theorem sat_eq (p q : Poly) : Sat x (eqD p q) ↔ polyValue p x = polyValue q x := by
  simp [eqD,int_sign_zero,sub_eq_zero]

@[simp] theorem sat_lt (p q : Poly) : Sat x (ltD p q) ↔ polyValue p x < polyValue q x := by
  have h (a : ℝ) : (sign a : ℤ) = 1 ↔ 0 < a := by
    conv_rhs => rw [← sign_eq_one_iff]
    rcases (sign a).trichotomy with h | h | h <;> rw [h] <;> decide
  simp [ltD,h,sub_pos]

@[simp] theorem sat_le (p q : Poly) : Sat x (leD p q) ↔ polyValue p x ≤ polyValue q x :=
  by simp [leD]

@[simp] theorem sat_abs (p q : Poly) : Sat x (absD p q) ↔ |polyValue p x| ≤ polyValue q x :=
  by simp [absD,abs_le,neg_le, and_comm]

@[simp] theorem sat_holds (s : Formula) (l : List Poly) :
    Sat x (holdsD s l) ↔ Holds s (values x l) := by
  simp only [holdsD,sat_any,sat_every,Holds,values]
  apply exists_congr
  intro g
  refine and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun _ => ?_
  split <;> simp

/-- Primitive recursive decision for a uniform family of first-order real conditions. -/
theorem decide_real [Primcodable α] {P : α → Prop} (d : α → DNF) (hd : Primrec d)
    (he : ∀ a, Sat [] (d a) ↔ P a) : PrimrecPred P := (pr_sat.comp hd).of_eq he

end Attainable.QE
end
