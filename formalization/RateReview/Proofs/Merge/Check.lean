module

public import RateReview.Proofs.Merge.Code

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}


structure Label (g : Net) (C : Clock) (A : Type) where
  z : Tick C A
  mail : Mailbox g 2
  pair : Probe.Pair
  deriving Fintype

def seed (g : Net) (C : Clock) (A : Type) : Label g C A :=
  ⟨Tick.start,fun _ => 0,label 0 0 0⟩

instance : Nonempty (Label g C A) := ⟨seed ..⟩

def depth (C : Clock) := 2*C.span+1

def flag (m : Mailbox g 2) (e : Link g) : Bool := decide ((m e).val = 2)

def received (e : Link g) (a : Label g C A) := flag a.mail e

def advance (F : Join g) (q : Tick C A) (p : Probe.Pair) (m : Mailbox g 2) : Probe.Pair :=
  match q with
  | .wait _ => label 0 0 0
  | .row j _ _ => if j.val=0 then
      p.step (flag m (F.port false)) (flag m (F.port true)) else p

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}


def tag (F : Join g) (y : Joint g (depth C) (Label g C A)) := (y F.key).1.z

def Sync (F : Join g) (y : Joint g (depth C) (Label g C A)) :=
  ∀ v, (y v).1.z = tag F y

def Reports (L : Load F C E A) (y : Joint g (depth C) (Label g C A)) :=
  ∀ e, L.size (tag F y) e = 2 →
    ((y (src F.hg e)).2.2 none = true ∨ ¬(slot E (tag F y) ∧ F.used e)) →
    received e (y (dst F.hg e)).1 = (y (src F.hg e)).2.2 (some e)

def Prior (F : Join g) (y : Joint g (depth C) (Label g C A)) :=
  ((y F.sink).2.1 ⟨0,Nat.succ_pos _⟩).map Prod.fst

def Correct (F : Join g) (y : Joint g (depth C) (Label g C A)) :=
  tag F y = Tick.start ∧ (y F.sink).1.pair = label 0 0 0 ∨
    ∃ x, Prior F y = some x ∧ Follows x.z (tag F y) ∧
      (y F.sink).1.pair = advance F (tag F y) x.pair (y F.sink).1.mail

def offset (C : Clock) (E : Screen S) (m : ℕ) (i : Index E) :=
  m + (last C).val - (i.val+1)

def cell (F : Join g) (E : Screen S) (y : Joint g (depth C) (Label g C A))
    (b : Bool) (m : ℕ) :=
  unpack E fun i => ((saved y F.sink (offset C E m i)).map
    (fun a => received (F.port b) a.1)).getD false

def Test (F : Join g) (D : Law S A E) (y : Joint g (depth C) (Label g C A)) :=
  ∀ l a x, tag F y = Tick.row l a x → l.val+1=C.span → Clean y →
    Rule D a (x.map (fun c => (c,cell F E y false C.span))) (y F.sink).1.pair
      (cell F E y false 0) (cell F E y true 0).here

def watch [Fintype A] (L : Load F C E A) (D : Law S A E) :=
  observer (fun a : Label g C A => decide (a.z=Tick.start))
    (fun y => Sync F y ∧ Reports L y ∧ Correct F y ∧ Test F D y)

variable [Fintype A]

abbrev record (L : Load F C E A) (D : Law S A E) r u t :=
  (watch L D).record r u t

def Accept (L : Load F C E A) (D : Law S A E) (r : Inputs g (K g))
    (u : Moves g (Label g C A)) := ∀ t, (watch L D).watch.OK r u t

theorem prior_zero : Prior F (record L D r u 0) = none := by
  rw [Prior,record,Check.old]; rfl

theorem prior_some (hn : (u (t+1) F.sink).z ≠ Tick.start) :
    Prior F (record L D r u (t+1)) = some (u t F.sink) := by
  obtain ⟨q,hq⟩ := (watch L D).latest r u F.sink t (decide_eq_false hn)
    (by change some (depth C) ≠ some 0; simp [depth])
  rw [Prior,record,hq]; rfl

end Merge

end Attainable
end
