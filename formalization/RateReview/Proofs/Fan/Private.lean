module

public import RateReview.Proofs.Fan.Update

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Fan
open Effective Grid Wire Design Signal Storage Library Probe Guard Branch

variable {g : Net} {p : Plant} {e o : Link g} {s : Protocol p} {t i k N : ℕ}
variable {S A : Type} {E : Screen S} {F : Fork g} {L : Load F A} {D : Law S A E}
  {r : Inputs g (Link g)} {u : Moves g (U g A E 2)} {f : ℕ → A} [Fintype A]


theorem distinct (F : Fork g) : F.b ≠ F.a := by
  intro he
  exact F.diff (congrArg (dst F.hg) he)

def trial (F : Fork g) (k : ℕ) (b c : Bits) : Inputs g (Link g) :=
  fun t v e => if v = F.key then if e=F.a then b (t-(k+1)) else c (t-(k+1)) else false

theorem trial_stream (F : Fork g) (k : ℕ) (b c : Bits) :
    read (trial F k b c) k F F.a = b ∧ read (trial F k b c) k F F.b = c := by
  constructor <;> funext t <;>
    simp [read,trial,distinct,show k+(t+1)-(k+1)=t by omega]

variable (w : Channel g (Link g) (U g A E 2) 2 p)

def trace (F : Fork g) (s : Protocol p) (t : ℕ) := (w.fixed s F.key t).z

theorem trace_eq (F : Fork g) (s : Protocol p) (r) (t : ℕ) :
    (w.moves s r t F.key).z = trace w F s t := by
  rw [w.fixed_eq F.priv]; rfl

variable (hl : Legal p s) (h : ∀ r t, (watch L D).watch.OK r (w.moves s r) t)
include hl h

theorem private_move (he : e=F.a ∨ e=F.b) {r r' : Inputs g (Link g)}
    (ho : ∀ i v, v ≠ F.key → r i v = r' i v)
    (hb : ∀ i, r i F.key e = r' i F.key e) :
    w.moves s r t (dst F.hg e) = w.moves s r' t (dst F.hg e) := by
  have hs : src F.hg e = F.key := by rcases he with rfl | rfl; rfl; exact F.same
  apply saturated w (read := fun x => flag x e) (j := e) hl (F.unique e)
  · intro z i
    rw [reports (h z i),L.full _ _ he]
    simp [reportBit]
  · change Outside F.hg e r r' t
    unfold Outside; rw [hs]; exact fun i _ => ho i
  · change ∀ i ≤ t, r i (src F.hg e) e = r' i (src F.hg e) e
    rw [hs]; exact fun i _ => hb i

theorem complies : Obeys D (fun t => (trace w F s t).1) := by
  let trial₀ := trial F 0 (fun _ => false) (fun _ => false)
  refine ⟨by dsimp only; rw [← trace_eq w _ _ trial₀]; exact init (h _ _),?_⟩
  intro k N f hs
  let run (a b) := w.moves s (trial F k a b)
  let x (a : Bits) := responses (run a a) k F.left
  let y (b : Bits) (i) := (responses (run b b) k F.right i).here
  have hx (a b) : responses (run a b) k F.left = x a := by
    funext i
    apply congrArg Act.cell
    apply private_move w hl h (.inl rfl)
    · intro j v hv; funext e; simp [trial,hv]
    intro j; simp [trial]
  have hy (a b i) : (responses (run a b) k F.right i).here = y b i := by
    apply congrArg View.here
    apply congrArg Act.cell
    apply private_move w hl h (.inr rfl)
    · intro j v hv; funext e; simp [trial,hv]
    intro j; simp [trial,distinct]
  have hh (i) (hi : i < N) : Fair D f x y i := by
    intro a b
    let r := trial F k a b
    have hh : Segment (fun j => (w.moves s r j F.key).z.1) k N f := by
      simp only [trace_eq]; exact hs
    have hr := rule (h r) hh hi
    change Rule D _ (old f (responses (run a b) k F.left) i)
      (compareAt (read (trial F k a b) k F F.a)
        (read (trial F k a b) k F F.b) (i+1))
      (responses (run a b) k F.left i) (responses (run a b) k F.right i).here at hr
    rw [hx,hy,(trial_stream ..).1,(trial_stream ..).2] at hr
    exact hr
  intro i hi
  exact (Probe.recover (t := i) (fun j hj => hh _ (hj.trans_lt hi))).1 i (by omega)

theorem bound_clock (e : Link g) (t : ℕ) :
    L.size (trace w F s t) e ≤ s.clock (w.link.symm e) t := by
  by_cases he : L.size (trace w F s t) e = 2
  · rw [he]
    apply w.binary hl (F.unique e) e (fun x => flag x e)
    intro r
    have hr := reports (h r t) e
    rw [trace_eq,he] at hr
    simpa only [reportBit,decide_true,Bool.true_and] using hr
  have hm := (L.bounds (trace w F s t) e).2
  exact le_trans (by omega : _ ≤ 1) (hl.1 _ _).1

end Fan

end Attainable
end
