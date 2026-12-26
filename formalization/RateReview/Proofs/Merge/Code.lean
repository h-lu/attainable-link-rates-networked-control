module

public import RateReview.Proofs.Merge.Memory

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}


structure Join (g : Net) where
  hg : GraphOK g
  unique : ∀ e, Wire.Unique g e
  port : Bool → Link g
  common : ∀ b, dst hg (port b) = dst hg (port false)
  diff : src hg (port false) ≠ src hg (port true)
  priv : Source g (src hg (port false))

namespace Join

variable (F : Join g)
abbrev key := src F.hg (F.port false)
abbrev node (b) := src F.hg (F.port b)
abbrev sink := dst F.hg (F.port false)
def used (e : Link g) := ∃ b, e = F.port b

end Join

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}



abbrev Index (E : Screen S) := Fin (Fintype.card (View E.X))
def width (E : Screen S) := Fintype.card (View E.X)+1

def encode (E : Screen S) (v : View E.X) (j : Index E) :=
  decide (Fintype.equivFin _ v = j)

theorem injective (E : Screen S) : Function.Injective (encode E) := by
  intro x y h
  have hh := congrFun h (Fintype.equivFin _ y)
  simp [encode] at hh
  exact hh

def unpack (E : Screen S) : (Index E → Bool) → View E.X :=
  let : Nonempty (View E.X) := ⟨solid E.blank⟩
  Function.invFun (encode E)

theorem unpack_encode (E : Screen S) (v : View E.X) : unpack E (encode E v) = v := by
  let : Nonempty (View E.X) := ⟨solid E.blank⟩
  exact Function.leftInverse_invFun (injective E) _

def bit (E : Screen S) (w : Tick C A) (v : View E.X) :=
  match w with
  | .wait _ => false
  | .row j _ _ => if hi : j.val-1 < Fintype.card (View E.X) then encode E v ⟨_,hi⟩ else false

def slot (E : Screen S) : Tick C A → Prop
  | .wait _ => False
  | .row j _ _ => 0 < j.val ∧ j.val < width E

structure Load (F : Join g) (C : Clock) (E : Screen S) (A : Type) where
  len : C.width = width E
  ask : Option A → Link g → ℕ
  bounds : ∀ x e, 1 ≤ ask x e ∧ ask x e ≤ 2
  active : ∀ z : Tick C A, z.fires ∨ slot E z → ∀ e, F.used e → ask z.bill e = 2

namespace Load

variable (L : Load F C E A)

def size (q : Tick C A) (e : Link g) := L.ask q.bill e

include L in
theorem length : width E ≤ C.span := by
  rw [← L.len]
  exact Nat.le_add_left ..

def phase (i : Index E) : Fin C.span :=
  ⟨i.val+1,lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) L.length⟩

theorem response (i : Index E) (a : A) (x : Option A) :
    slot E (.row (L.phase i) a x) := ⟨Nat.succ_pos _,Nat.succ_lt_succ i.isLt⟩

theorem correct (i : Index E) (a : A) (x : Option A) (v) :
    bit E (.row (L.phase i) a x) v = encode E v i := by
  simp [phase,bit,i.isLt]

end Load

end Merge

end Attainable
end
