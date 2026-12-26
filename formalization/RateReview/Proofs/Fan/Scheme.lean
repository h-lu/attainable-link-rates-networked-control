module

public import RateReview.Proofs.Fan.Private

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

variable {g : Net} {p : Plant} {e o : Link g} {s : Protocol p} {t i k N : ℕ}
namespace Load
variable {S A : Type} {E : Screen S} {F : Fork g} (L : Load F A) (D : Law S A E)
  (f : ℕ → A) [Fintype A]

open Branch.Plan
def selected (F : Fork g) (v : Site g) := if v = F.left then F.a else F.b

def listener (F : Fork g) (v : Site g) :
    Reader (Call A) (View E.X) (U g A E 2) (Mailbox g 2) where
  init := seed g A E 2
  mark z _ a := z.1.isSome && decide ((a (selected F v)).val = 2)
  change z _ m y := ⟨z,m,label 0 0 0,y⟩

def scheme (E : Screen S) : Scheme g (Call A) (View E.X) (Link g) (U g A E 2) 2 where
  size := L.size
  send e := ⟨0, fun _ _ _ => false, fun z _ y _ => Library.code 2 (amount (L.size z e) (y e))⟩
  act := listener F
  limits := L.bounds
  ok := by
    intro e z s y v
    have h := L.bounds z e
    change 1 ≤ (Library.code 2 (amount (L.size z e) (y e))).val ∧
      (Library.code 2 (amount (L.size z e) (y e))).val ≤ L.size z e
    have hb := Fan.bounds (L.size z e) (y e) h.1
    rw [code_le (hb.2.trans h.2)]
    exact hb

variable (w : Channel g (Link g) (U g A E 2) 2 p)

def protocol (L : Load F A) (D : Law S A E) (f : ℕ → A)
    (w : Channel g (Link g) (U g A E 2) 2 p) :=
  (L.scheme E).protocol w (feed D f)

variable (r : Inputs g (Link g))

def mail (L : Load F A) (D : Law S A E) (f : ℕ → A) (r : Inputs g (Link g)) (v : Site g) :=
  (L.scheme E).incoming (feed D f) r F.hg v

omit [Fintype A] in
theorem letter (e : Link g) (i : ℕ) :
    ((L.mail D f r (dst F.hg e) i) e).val =
      amount (L.size (schedule (launch f) i) e) (r i (src F.hg e) e) := by
  rw [mail,Scheme.incoming,ite_eq_left rfl,Scheme.sourceState,Reader.state_succ]
  apply code_le
  exact (Fan.bounds _ _ (L.bounds _ e).1).2.trans (L.bounds ..).2

omit [Fintype A] in
theorem copy_bit (e : Link g) (he : e = F.a ∨ e = F.b) (i : ℕ) :
    decide (((L.mail D f r (dst F.hg e) i) e).val = 2) = r i (src F.hg e) e := by
  rw [letter,L.full _ e he]; cases h : r i (src F.hg e) e <;> rfl

theorem outcome (i : ℕ) (v : Site g) :
    w.moves (L.protocol D f w) r i v =
      (Reader.step (listener F v) (feed D f) i
        ((listener F v).state (feed D f) (L.mail D f r v) i) (L.mail D f r v i)).2 := by
  rw [protocol,Scheme.moves,Scheme.receiver,Reader.state_succ]
  rfl

theorem signal (i : ℕ) (v : Site g) :
    (w.moves (L.protocol D f w) r i v).z = schedule (launch f) i := by
  rw [outcome]; rfl

theorem reports (i : ℕ) : Reports L (r i) (w.moves (L.protocol D f w) r i) := by
  intro e
  rw [signal,outcome]
  change decide (((L.mail D f r (dst F.hg e) i) e).val = 2) = _
  rw [letter]
  unfold amount; split <;> simp_all only [decide_true,decide_false,show ¬(1 = (2:ℕ)) by decide]

end Load

end Fan

end Attainable
end
