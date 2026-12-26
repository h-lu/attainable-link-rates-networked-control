module

public import RateReview.Proofs.Branch.Private

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

namespace Plan
variable {T : Tree g} (L : Plan T A P) (D : Law S A E) (f : ℕ → A) [Fintype A]

def feed : Feed (Call A) (View E.X) where
  word := schedule (launch f)
  view t i := E.view (D.state f (t-1)) (i-1)

def selected (T : Tree g) (v : Site g) := if v = T.left then T.a else T.c

def seed (g : Net) (A : Type) (E : Screen S) (P : ℕ) : U g A E P :=
  ⟨(none,false),fun _ => 0,label 0 0 0,solid E.blank⟩

def listener (T : Tree g) (v : Site g) :
    Reader (Call A) (View E.X) (U g A E P) (Mailbox g P) where
  init := seed g A E P
  mark z _ a := z.1.isSome && decide ((a (selected T v)).val = 2)
  change z x m y :=
    ⟨z,m,if z.1 = none then label 0 0 0 else
      x.pair.step (decide ((m T.b).val=2)) (decide ((m T.d).val=2)),y⟩

def scheme (E : Screen S) : Scheme g (Call A) (View E.X) (K P) (U g A E P) P where
  size := L.size
  send e := ⟨0, fun _ _ _ => false, fun z _ y _ => Library.code P (need (L.size z e) y)⟩
  act := listener T
  limits := L.bound
  ok := by
    intro e z s y v
    have h := L.bound z e
    change 1 ≤ (Library.code P (need (L.size z e) y)).val ∧
      (Library.code P (need (L.size z e) y)).val ≤ L.size z e
    have hb : need (L.size z e) y ≤ P := (min_le_right ..).trans h.2
    rw [code_le hb]
    exact ⟨le_min (Nat.succ_pos _) h.1,min_le_right ..⟩

variable (w : Channel g (K P) (U g A E P) P p)

def protocol (L : Plan T A P) (D : Law S A E) (f : ℕ → A)
    (w : Channel g (K P) (U g A E P) P p) :=
  (L.scheme E).protocol w (feed D f)

variable (r : Inputs g (K P))

def mail (L : Plan T A P) (D : Law S A E) (f : ℕ → A) (r : Inputs g (K P)) (v : Site g) :=
  (L.scheme E).incoming (feed D f) r T.hg v

omit [Fintype A] in
theorem letter (e : Link g) (i : ℕ) :
    ((L.mail D f r (dst T.hg e) i) e).val =
      need (L.size (schedule (launch f) i) e) (r i (src T.hg e)) := by
  rw [mail,Scheme.incoming,ite_eq_left rfl,Scheme.sourceState,Reader.state_succ]
  apply code_le
  exact (min_le_right ..).trans (L.bound ..).2

omit [Fintype A] in
theorem copy_bit (e : Link g) (he : T.branch e) (i : ℕ) :
    decide (((L.mail D f r (dst T.hg e) i) e).val = 2) = digit (r i (src T.hg e)) := by
  simp only [letter,L.copy _ e he,digit]

theorem outcome (i : ℕ) (v : Site g) :
    w.moves (L.protocol D f w) r i v =
      (Reader.step (listener T v) (feed D f) i
        ((listener T v).state (feed D f) (L.mail D f r v) i) (L.mail D f r v i)).2 := by
  rw [protocol,Scheme.moves,Scheme.receiver,Reader.state_succ]
  rfl

theorem signal (i : ℕ) (v : Site g) :
    (w.moves (L.protocol D f w) r i v).z = schedule (launch f) i := by
  rw [outcome]; rfl

theorem reports (i : ℕ) : L.Report (r i) (w.moves (L.protocol D f w) r i) := by
  intro e
  rw [signal,outcome]
  exact L.letter D f r e i

end Plan

end Branch

end Attainable
end
