module

public import RateReview.Proofs.QE.Query

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


/-- Finite disjunctions of sign conditions. The leftmost coordinate is bound first. -/
abbrev DNF := List Guard

def Sat (x : List ℝ) (d : DNF) : Prop := ∃ g ∈ d, active x g

def andD (d e : DNF) : DNF := d.flatMap fun g => e.map fun h => g ++ h
def notG (g : Guard) : DNF :=
  g.flatMap fun t => ([-1,0,1] : List ℤ).flatMap fun z =>
    if z = t.2 then [] else [[(t.1,z)]]
def notD (d : DNF) : DNF := d.foldr (fun g e => andD (notG g) e) [[]]
def impD (d e : DNF) : DNF := notD d ++ e
def trueRows (s : Cases Bool) : DNF := s.flatMap fun t => if t.2 = true then [t.1] else []
def liftG (g : Guard) : USystem := g.map fun t => (liftU t.1,t.2)
def exD (d : DNF) : DNF := d.flatMap fun g => trueRows (existsC (liftG g))
def allD (d : DNF) : DNF := notD (exD (notD d))
def exN (n : ℕ) (d : DNF) := exD^[n] d
def allN (n : ℕ) (d : DNF) := notD (exN n (notD d))

@[fun_prop] theorem pr_andD : Primrec (fun t : DNF × DNF => andD t.1 t.2) := by
  unfold andD
  fun_prop

@[fun_prop] theorem pr_notG : Primrec notG := by
  unfold notG
  fun_prop

@[fun_prop] theorem pr_notD : Primrec notD := by
  unfold notD
  fun_prop

@[fun_prop] theorem pr_impD : Primrec (fun t : DNF × DNF => impD t.1 t.2) := by
  unfold impD
  fun_prop

@[fun_prop] theorem pr_trueRows : Primrec trueRows := by
  unfold trueRows
  fun_prop

@[fun_prop] theorem pr_liftG : Primrec liftG := by
  unfold liftG
  fun_prop

@[fun_prop] theorem pr_exD : Primrec exD := by
  unfold exD
  fun_prop

@[fun_prop] theorem pr_allD : Primrec allD := by
  unfold allD
  fun_prop

@[fun_prop] theorem pr_exN : Primrec (fun t : ℕ × DNF => exN t.1 t.2) := by
  unfold exN
  fun_prop

@[fun_prop] theorem pr_allN : Primrec (fun t : ℕ × DNF => allN t.1 t.2) := by
  unfold allN
  fun_prop

@[fun_prop] theorem pr_sat : PrimrecPred (Sat []) := by unfold Sat; fun_prop

variable (x : List ℝ)

@[simp] theorem sat_nil : ¬ Sat x [] := by simp [Sat]
@[simp] theorem sat_true : Sat x [[]] := by simp [Sat]
@[simp] theorem sat_cons (g : Guard) (d : DNF) : Sat x (g :: d) ↔ active x g ∨ Sat x d :=
  by simp [Sat]
@[simp] theorem sat_or (d e : DNF) : Sat x (d ++ e) ↔ Sat x d ∨ Sat x e :=
  by simp only [Sat,List.mem_append,or_and_right,exists_or]

@[simp] theorem sat_and (d e : DNF) : Sat x (andD d e) ↔ Sat x d ∧ Sat x e := by
  simp only [Sat,andD,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨g,hg,h,hh,rfl⟩,ha⟩
    obtain ⟨h₁,h₂⟩ := (active_append _ _).mp ha
    exact ⟨⟨g,hg,h₁⟩,h,hh,h₂⟩
  · rintro ⟨⟨g,hg,h₁⟩,h,hh,h₂⟩
    exact ⟨_,⟨g,hg,h,hh,rfl⟩,(active_append _ _).mpr ⟨h₁,h₂⟩⟩

@[simp] theorem active_singleton (p : Poly) (z : ℤ) :
    active x [(p,z)] ↔ (sign (polyValue p x) : ℤ) = z := by simp [active,checks]

@[simp] theorem sat_notG (g : Guard) : Sat x (notG g) ↔ ¬ active x g := by
  simp only [Sat,notG,List.mem_flatMap,active,checks,not_forall]
  constructor
  · rintro ⟨h,⟨t,ht,z,_,hh⟩,ha⟩
    split at hh
    · simp at hh
    next hn =>
      rw [List.mem_singleton.mp hh] at ha
      exact ⟨t,ht,((active_singleton _ _ _).mp ha) ▸ hn⟩
  · rintro ⟨t,ht,hn⟩
    let z : ℤ := sign (polyValue t.1 x)
    have hz : z ∈ ([-1,0,1] : List ℤ) := by
      unfold z
      rcases (sign (polyValue t.1 x)).trichotomy with h | h | h <;> simp [h]
    exact ⟨[(t.1,z)],⟨t,ht,z,hz,by simp [z,hn]⟩,(active_singleton _ _ _).mpr rfl⟩

@[simp] theorem sat_not (d : DNF) : Sat x (notD d) ↔ ¬ Sat x d := by
  induction d with
  | nil => simp [notD]
  | cons g d ih =>
    unfold notD at *
    rw [List.foldr_cons,sat_and,sat_notG,ih,sat_cons,not_or]

@[simp] theorem sat_imp (d e : DNF) : Sat x (impD d e) ↔ (Sat x d → Sat x e) := by
  rw [impD,sat_or,sat_not,imp_iff_not_or]

theorem sat_rows {t : Cases Bool} {b : Bool} (h : Runs x t b) : Sat x (trueRows t) ↔ b = true := by
  rw [eq_comm,← h]
  simp only [Sat,trueRows,List.mem_flatMap]
  constructor
  · rintro ⟨g,⟨⟨u,i⟩,hu,hg⟩,ha⟩
    cases i <;> simp at hg
    subst g
    exact ⟨u,hu,ha⟩
  · rintro ⟨g,hm,ha⟩
    exact ⟨g,⟨(g,true),hm,by simp⟩,ha⟩

theorem atPoint_lift (g : Guard) (y : ℝ) :
    atPoint (liftG g) (readU x) y ↔ active (y :: x) g := by
  simp only [atPoint,liftG,checks,List.forall_mem_map,sig,eval_lift,active]

@[simp] theorem sat_ex (d : DNF) : Sat x (exD d) ↔ ∃ y, Sat (y :: x) d := by
  have he (g : Guard) : Sat x (trueRows (existsC (liftG g))) ↔ ∃ y, active (y :: x) g := by
    rw [sat_rows _ (runs_exists _ _),decide_eq_true_eq]
    simp only [atPoint_lift]
  change (∃ h ∈ d.flatMap _, active x h) ↔ _
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨h,⟨g,hg,hh⟩,ha⟩
    obtain ⟨y,hy⟩ := (he g).mp ⟨h,hh,ha⟩
    exact ⟨y,g,hg,hy⟩
  · rintro ⟨y,g,hg,hy⟩
    obtain ⟨h,hh,ha⟩ := (he g).mpr ⟨y,hy⟩
    exact ⟨h,⟨g,hg,hh⟩,ha⟩

@[simp] theorem sat_all (d : DNF) : Sat x (allD d) ↔ ∀ y, Sat (y :: x) d := by simp [allD]

@[simp] theorem sat_exN (n : ℕ) (d : DNF) :
    Sat x (exN n d) ↔ ∃ l : List ℝ, l.length = n ∧ Sat (l ++ x) d := by
  induction n generalizing d with
  | zero => simp [exN]
  | succ n ih =>
    change Sat x (exN n (exD d)) ↔ _
    rw [ih]
    simp only [sat_ex]
    constructor
    · rintro ⟨l,hl,y,hy⟩
      exact ⟨y :: l,by simp [hl],hy⟩
    · rintro ⟨_ | ⟨y,l⟩,hl,hy⟩
      · simp at hl
      exact ⟨l,Nat.succ.inj hl,y,hy⟩

@[simp] theorem sat_allN (n : ℕ) (d : DNF) :
    Sat x (allN n d) ↔ ∀ l : List ℝ, l.length = n → Sat (l ++ x) d := by simp [allN]

end Attainable.QE
end
