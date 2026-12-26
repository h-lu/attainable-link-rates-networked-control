module

public import RateReview.Proofs.Library.Fixed
public import RateReview.Proofs.Guard.Network

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

structure Tree (g : Net) where
  hg : GraphOK g
  a : Link g
  b : Link g
  c : Link g
  d : Link g
  distinct : src hg a ≠ src hg c
  ab : src hg b = src hg a
  cd : src hg d = src hg c
  join : dst hg b = dst hg d
  priv : Source g (src hg a)
  far : ∀ e, dst hg e = dst hg a → src hg e ≠ src hg c
  other : ∀ e, dst hg e = dst hg c → src hg e ≠ src hg a
  unique : ∀ e, Unique g e

namespace Tree
variable (T : Tree g)

abbrev key := src T.hg T.a
abbrev aux := src T.hg T.c
abbrev left := dst T.hg T.a
abbrev right := dst T.hg T.c
abbrev center := dst T.hg T.b

def branch (e : Link g) := e = T.a ∨ e = T.b ∨ e = T.c ∨ e = T.d

end Tree

structure Plan (T : Tree g) (A : Type) (P : ℕ) where
  high : 2 ≤ P
  size : Call A → Link g → ℕ
  bound : ∀ x e, 1 ≤ size x e ∧ size x e ≤ P
  copy : ∀ x e, T.branch e → size x e = 2

abbrev K (P : ℕ) := Fin (P+1)

structure Act (g : Net) (A X : Type) (P : ℕ) where
  z : Call A
  mail : Mailbox g P
  pair : Probe.Pair
  cell : View X
  deriving Fintype

abbrev U (g : Net) (A : Type) (E : Screen S) (P : ℕ) := Act g A E.X P

instance act_nonempty : Nonempty (U g A E P) :=
  ⟨(⟨(none,false),fun _ => 0,label 0 0 0,solid E.blank⟩ : Act g A E.X P)⟩

def need (m : ℕ) (r : Letter (K P)) := min ((pick r).val+1) m

def digit (r : Letter (K P)) := decide (need 2 r = 2)

def setBit (P : ℕ) (x : Bool) : Letter (K P) :=
  Storage.encode (Library.code P (if x then 1 else 0))

theorem digit_setBit (hP : 2 ≤ P) (x) : digit (setBit P x) = x := by
  cases x <;> simp [digit,setBit,need,Library.code_le (by omega : 1 ≤ P)]

variable (T : Tree g)

abbrev Actions (g : Net) (A : Type) (E : Screen S) (P : ℕ) := Site g → U g A E P

def bits (x : Actions g A E P) (e : Link g) := decide (((x (dst T.hg e)).mail e).val = 2)

def memory (z : Actions g A E P) :=
  if (z T.key).z.1 = none then label 0 0 0 else (z T.center).pair

def past (z : Actions g A E P) :=
  (z T.key).z.1.map (fun a => (a,(z T.left).cell))

def condition (D : Law S A E) (a : A) (z x : Actions g A E P) :=
  (x T.center).pair = (memory T z).step (bits T x T.b) (bits T x T.d) ∧
    Rule D a (past T z) (x T.center).pair (x T.left).cell (x T.right).cell.here

end Branch

end Attainable
end
