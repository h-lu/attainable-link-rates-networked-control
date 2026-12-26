module

public import RateReview.Proofs.Guard.Bounds
public import RateReview.Proofs.Wire.Test
public import RateReview.Proofs.Wire.Direct

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Guard
open Design Effective Signal Storage Wire

variable {X H I : Type} [Fintype X] [Fintype H] [Fintype I] [Nonempty H]
  {P n : ℕ} {c : LogCode} {p : Plant} {B : ℝ}
  {τ : Attainable.Row} {Y : Kind}

def g : Net := ⟨3,[(0,1),(0,2)]⟩

def key : Site g := ⟨0,by decide⟩
def guard (b : Bool) : Link g := if b then ⟨1,by decide⟩ else ⟨0,by decide⟩
def index (e : Link g) := decide (e.val=1)
def port (b : Bool) : Site g := if b then ⟨2,by decide⟩ else ⟨1,by decide⟩
def back (v : Site g) := decide (v.val=2)

@[simp] theorem index_guard (b : Bool) : index (guard b) = b := by cases b <;> rfl
@[simp] theorem guard_index (e : Link g) : guard (index e) = e := by fin_cases e <;> rfl
@[simp] theorem back_port (b : Bool) : back (port b) = b := by cases b <;> rfl
theorem key_src (hg : GraphOK g) (b) : src hg (guard b) = key := by cases b <;> rfl
theorem port_dst (hg : GraphOK g) (b) : dst hg (guard b) = port b := by cases b <;> rfl

theorem graph : GraphOK g := by
  rintro a ha
  simp [g] at ha
  rcases ha with rfl | rfl <;> decide

theorem private_key : Source g key := by intro e; fin_cases e <;> decide
theorem unambiguous (b) : Unique g (guard b) := by
  intro e
  cases b <;> fin_cases e <;> decide

abbrev Act (X : Type) := Call X × Bool

def test (X : Type) : Check g Unit (Act X) Bool where
  init _ := false
  clear _ a := decide (a.1.1 = none)
  step _ _ _ _ := true
  depth := some 1
  accept y :=
    ((y key).2.1 = true ∨ (y key).1.1.1 = none) ∧
    ∀ b, on (y key).1.1 b → (y (port b)).1.2 = (y key).2.2 ()

def impose (C : Program (Option X) H I) : Program (Act X) H I := fun a => C a.1.1

omit [Fintype X] [Fintype H] [Nonempty H] in
theorem induced (C : Program (Option X) H I) (n) (u : ℕ → Act X) (h) (t) :
    (impose C).high n u h t = C.high n (fun i => (u i).1.1) h t := by
  induction t with
  | zero => rfl
  | succ i ih => rw [Program.high,Program.high,ih]; rfl

def direct (X : Type) (hP : 2 ≤ P) : Direct g Unit (Act X) (Call X) P where
  size a e := if on a (index e) then 2 else 1
  send a e y := if on a (index e) ∧ y () = true then 2 else 1
  act a v m := (a,decide (m (guard (back v)) = 2))
  limits := by intro a e; split <;> omega
  ok := by intro a e y; split_ifs <;> simp_all

def schedule (u : ℕ → Option X) (t : ℕ) : Call X := (u t,phase t)
def Single (u : ℕ → Option X) := u 0 = none ∧ ∀ i, u (i+1) ≠ none

variable (w : Channel g Unit (Act X) P p) {u : ℕ → Option X}

def protocol (w : Channel g Unit (Act X) P p) (u : ℕ → Option X) :=
  (direct X w.common.1).protocol w (schedule u)

theorem control (r : Inputs g Unit) (i v) :
    (w.moves (protocol w u) r i v).1 = schedule u i := by
  rw [protocol,Direct.moves]; rfl

theorem reports (r : Inputs g Unit) (i b) (h : on (schedule u i) b) :
    (w.moves (protocol w u) r i (port b)).2 = r i key () := by
  rw [protocol,Direct.moves]
  change decide ((direct X w.common.1).arrive w.graphOK _ _ _ (guard (back _)) = 2) = _
  have he : (g.links.get (guard b)).2 = (port b).val := congrArg Fin.val (port_dst graph b)
  simp only [back_port,Direct.arrive,ite_eq_left he,direct,index_guard,h,true_and,key_src]
  cases r i key () <;> rfl

theorem achieves (hu : Single u) (r : Inputs g Unit) :
    (test X).watch.LegalMoves r (w.moves (protocol w u) r) := by
  constructor
  · intro v
    change decide ((_ : Act X).1.1 = none) = true
    rw [control]
    simp [schedule,hu.1]
  intro i
  rw [Check.ok]
  constructor
  · change ((test X).record _ _ i key).2.1 = true ∨ (w.moves _ _ i key).1.1 = none
    rw [control]
    cases i with
    | zero => exact Or.inr hu.1
    | succ i =>
      have hc : (test X).clear key (w.moves (protocol w u) r (i+1) key) = false := by
        simp only [test,control,schedule,hu.2 i,decide_false]
      obtain ⟨q,hq⟩ := (test X).latest _ _ key _ hc (by simp [test])
      exact Or.inl hq
  · change ∀ b, on (w.moves _ _ i key).1 b → (w.moves _ _ i (port b)).2 = _
    rw [control]
    exact fun b => reports w r i b

end Guard

end Attainable
end
