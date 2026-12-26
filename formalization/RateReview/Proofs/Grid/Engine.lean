module

public import RateReview.Proofs.Grid.Registers

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


open Counter
variable {A Q : Type}

def room (k : ℕ) : Instruction Q → Prop
  | .stop => True
  | .write _ a _ _ => known k a
  | .branch a b _ _ => known k a ∧ known k b

def width : Instruction Q → ℕ
  | .stop => 0
  | .write _ a _ _ => a.getD 0
  | .branch a b _ _ => max (a.getD 0) (b.getD 0)

theorem has_room {k : ℕ} (i : Instruction Q) (h : width i < k) : room k i := by
  rcases i with _|⟨_,_|_,_,_⟩|⟨_|_,_|_,_,_⟩ <;>
    simp_all [width,room,known,max_lt_iff]

def readOrder (s : Store) : Instruction Q → Ordering
  | .branch a b _ _ => order (val s a) (val s b)
  | _ => .eq

def available : Instruction Q → Prop
  | .stop => False
  | _ => True

def pointer (q : Q) (o : Ordering) : Instruction Q → Q
  | .stop => q
  | .branch _ _ y n => if o = .eq then y else n
  | .write _ _ _ q => q

def changeStore (i : Instruction Q) (s : Store) :=
  match i with
  | .write j a inc _ => assign s j a inc
  | _ => s

theorem tests {k : ℕ} (i : Instruction Q) (h : room k i) (o : Ordering) :
    (regs k).Tests (fun s => available i ∧ readOrder s i = o) := by
  apply (Screen.constant _ _).and
  cases i with
  | branch => exact test_order h.1 h.2 _
  | _ => exact Screen.constant _ (Ordering.eq = o)

theorem writes {k : ℕ} (i : Instruction Q) (h : room k i) (P) :
    (regs k).Writes P (changeStore i) := by
  cases i with
  | write j a b _ => exact (write j h b).imp fun _ _ => trivial
  | _ => exact Screen.Writes.identity _ _

structure Engine (A : Type) where
  Q : Type
  [fin : Fintype Q]
  start : Q
  inst : Q → A → Instruction Q

attribute [instance] Engine.fin

namespace Engine

variable (D : Engine A)

abbrev State := D.Q × Store
abbrev Command := D.Q × A × Ordering

def initial : D.State := (D.start,0)
def allowed (s : D.State) (a : A) := available (D.inst s.1 a)

def run (s : D.State) (a : A) : D.State :=
  (execute s.2 (D.inst s.1 a)).getD s

def command (s : D.State) (a : A) : D.Command :=
  (s.1,a,readOrder s.2 (D.inst s.1 a))

theorem run_eq (q s a) :
    D.run (q,s) a =
      (pointer q (readOrder s (D.inst q a)) (D.inst q a),changeStore (D.inst q a) s) := by
  unfold run
  dsimp only
  cases D.inst q a <;> simp [execute,pointer,changeStore,readOrder,ordered]

theorem allowed_iff (s a) :
    D.allowed s a ↔ execute s.2 (D.inst s.1 a) = some (D.run s a) := by
  unfold allowed run
  cases D.inst s.1 a <;> simp [available,execute]

variable [Fintype A]
def k := (Finset.univ : Finset (D.Q × A)).sup (fun i => width (D.inst i.1 i.2)) + 1

theorem enough (q a) : room D.k (D.inst q a) := has_room _ <|
  Nat.lt_succ_of_le (Finset.le_sup (f := fun i : D.Q × A => width (D.inst i.1 i.2))
    (Finset.mem_univ (q,a)))

abbrev screen : Screen D.State := (Screen.control D.start).prod (regs D.k)

def rule : Law D.State D.Command D.screen where
  valid c s := s.1 = c.1 ∧ (available (D.inst c.1 c.2.1) ∧
    readOrder s.2 (D.inst c.1 c.2.1) = c.2.2)
  apply c s := D.run s c.2.1
  tests c := ((Screen.control_test D.start (fun q => q = c.1)).fst (regs D.k)).and
    ((tests _ (D.enough _ _) _).snd _)
  writes := by
    rintro ⟨q,a,o⟩
    let i := D.inst q a
    have h := Screen.control_write D.start (fun v => v = q) (fun _ => pointer q o i)
    apply (h.prod (writes _ (D.enough q a) (fun s => available i ∧ readOrder s i = o))).eq
    rintro ⟨v,s⟩ ⟨hv,_,ho⟩
    change v = q at hv
    subst v
    change readOrder s i = o at ho
    subst o
    exact (D.run_eq _ _ _).symm

theorem valid_iff (c s) :
    D.rule.valid c s ↔ D.allowed s c.2.1 ∧ c = D.command s c.2.1 := by
  rcases c with ⟨q,a,o⟩
  rcases s with ⟨v,u⟩
  simp only [rule,allowed,command,Prod.mk.injEq,true_and]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> subst_vars <;> simp_all

end Engine

end Grid

end Attainable
end
