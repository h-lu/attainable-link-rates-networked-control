module

public import RateReview.Proofs.Cross.Invisible

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d h : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

structure Label (E : Screen S) (A : Type) where
  time : Pulse
  bit : Bool
  cmd : A
  cell : View E.X

instance [Fintype A] : Fintype (Label E A) :=
  Fintype.ofEquiv (Pulse × Bool × A × View E.X) {
    toFun := fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
    invFun := fun l => (l.time,l.bit,l.cmd,l.cell)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

instance [Nonempty A] : Nonempty (Label E A) :=
  ⟨Frame.Tick.start,false,Classical.arbitrary _,solid E.blank⟩

abbrev Gate := Option (Bool × Probe.Pair)
abbrev Saved (E : Screen S) (A : Type) := Option (A × View E.X)
abbrev Memory (E : Screen S) (A : Type) := Option Pulse × Gate × Saved E A
abbrev MovesAt (g : Net) (E : Screen S) (A : Type) := Moves g (Label E A)
abbrev Form (g : Net) (E : Screen S) (A : Type) := Joint g Bool (Label E A) (Memory E A)

def enter (v : Gate) (a b : Bool) : Gate :=
  if a then (if b then some (true,label 0 0 0) else none) else
  if b then none else v

def advance (v : Gate) (q : Pulse) (a b : Bool) : Gate :=
  match q with
  | .wait _ => none
  | .row i _ _ =>
    if i.val = 0 then enter v a b else
    if i.val = 1 then v.map fun z => (false,z.2.step a b) else v

def save (v : Saved E A) (q : Pulse) (a : Label E A) : Saved E A :=
  match q with
  | .wait _ => none
  | .row i _ _ => if i.val = 1 then some (a.cmd,a.cell) else v

def first (F : Pair g) (a : Label E A) (b : Letter Bool) :=
  if F.pivot = F.tail false then b false else a.bit

def step (F : Pair g) (a : Label E A) (v : Memory E A) (b : Letter Bool) : Memory E A :=
  (some a.time,advance v.2.1 a.time (first F a b) (b true),save v.2.2 a.time a)

def Order (q : Pulse) (prev : Option Pulse) :=
  q = Frame.Tick.start ∨ ∃ a, prev = some a ∧ Frame.Follows a q

def Examine (D : Law S A E) (out : A → Token.Symbol) (q : Pulse) (u : Gate)
    (p : Saved E A) (l r : Label E A) (a b : Bool) :=
  ∀ x y, q = .row 1 x y → ∀ fresh pair, u = some (fresh,pair) →
    l.cmd = r.cmd ∧ out l.cmd = x ∧
      Rule D l.cmd (if fresh then none else p) (pair.step a b) l.cell r.cell.here

def input (F : Pair g) (a : Form g E A) (b : Bool) := (a (F.tail b)).2.2 b

def accept (F : Pair g) (D : Law S A E) (out : A → Token.Symbol) (a : Form g E A) :=
  let q := (a (F.head false)).1.time
  (∀ v, (a v).1.time = q) ∧
  (∀ b, due q b = 2 → (a (F.head b)).1.bit = input F a b) ∧
  Order q (a (F.head false)).2.1.1 ∧
  Examine D out q (a F.pivot).2.1.2.1 (a (F.head false)).2.1.2.2
    (a (F.head false)).1 (a (F.head true)).1 (input F a false) (input F a true)

def test (F : Pair g) (D : Law S A E) (out : A → Token.Symbol) :
    Check g Bool (Label E A) (Memory E A) where
  init _ := (none,none,none)
  clear _ a := decide (a.time = Frame.Tick.start)
  step _ := step F
  depth := none
  accept := accept F D out

def status (F : Pair g) (z : Time) (r : Inputs g Bool) : ℕ → Gate
  | 0 => none
  | t+1 => advance (status F z r t) (z t) (raw F r t false) (raw F r t true)

def past (F : Pair g) (z : Time) (l : MovesAt g E A) : ℕ → Saved E A
  | 0 => none
  | t+1 => save (past F z l t) (z t) (l t (F.head false))

def Sync (l : MovesAt g E A) (z : Time) := ∀ t v, (l t v).time = z t
def Echo (F : Pair g) (r : Inputs g Bool) (l : MovesAt g E A) (z : Time) :=
  ∀ t b, due (z t) b = 2 → (l t (F.head b)).bit = raw F r t b

def Tests (F : Pair g) (D : Law S A E) (out : A → Token.Symbol)
    (r : Inputs g Bool) (l : MovesAt g E A) (z : Time) :=
  ∀ t, Examine D out (z t) (status F z r t) (past F z l t)
    (l t (F.head false)) (l t (F.head true)) (raw F r t false) (raw F r t true)

end Cross

end Attainable
end
