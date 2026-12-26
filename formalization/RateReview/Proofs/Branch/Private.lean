module

public import RateReview.Proofs.Branch.Segment

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

namespace Plan
variable {T : Tree g} {L : Plan T A P} {D : Law S A E} [Fintype A]
  (w : Channel g (K P) (U g A E P) P p) {s : Protocol p}

def trial (T : Tree g) (P k : ℕ) (b c : Bits) : Inputs g (K P) :=
  fun t v => setBit P <|
    if v = T.key then b (t-(k+1)) else if v = T.aux then c (t-(k+1)) else false

omit [Fintype A] in
theorem trial_stream (L : Plan T A P) (k : ℕ) (b c : Bits) :
    stream (trial T P k b c) k T.key = b ∧ stream (trial T P k b c) k T.aux = c := by
  have he : T.aux ≠ T.key := T.distinct.symm
  constructor <;> funext t <;>
    simp [stream,trial,digit_setBit L.high,he,show k+(t+1)-(k+1)=t by omega]

def trace (T : Tree g) (s : Protocol p) (t : ℕ) := (w.fixed s T.key t).z

theorem trace_eq (T : Tree g) (s : Protocol p) (r) (t : ℕ) :
    (w.moves s r t T.key).z = trace w T s t := by
  rw [w.fixed_eq T.priv]; rfl

theorem complies (h : ∀ r t, (L.test D).watch.OK r (w.moves s r) t) :
    Obeys D (fun t => (trace w T s t).1) := by
  let trial₀ := trial T P 0 (fun _ => false) (fun _ => false)
  refine ⟨by dsimp only; rw [← trace_eq w _ _ trial₀]; exact zero (h _ _),?_⟩
  intro k N f hs
  let run (a b) := w.moves s (trial T P k a b)
  let x (a : Bits) := responses (run a a) k T.left
  let y (b : Bits) (i) := (responses (run b b) k T.right i).here
  have hx (a b) : responses (run a b) k T.left = x a := by
    funext i
    apply congrArg Act.cell
    apply w.moves_congr
    intro t ht e he
    apply w.packet_congr
    intro j _
    simp only [trial,ite_eq_right (T.far e he)]
  have hy (a b i) : (responses (run a b) k T.right i).here = y b i := by
    apply congrArg View.here
    apply congrArg Act.cell
    apply w.moves_congr
    intro t ht e he
    apply w.packet_congr
    intro j _
    simp only [trial,ite_eq_right (T.other e he)]
  have hh (i) (hi : i < N) : Fair D f x y i := by
    intro a b
    let r := trial T P k a b
    have hh : Segment (fun j => (w.moves s r j T.key).z.1) k N f := by
      simp only [trace_eq]; exact hs
    have hr := segment_rule (h r) hh i hi
    change Rule D _ (old f (responses (run a b) k T.left) i)
      (compareAt (stream (trial T P k a b) k T.key)
        (stream (trial T P k a b) k T.aux) (i+1))
      (responses (run a b) k T.left i) (responses (run a b) k T.right i).here at hr
    rw [hx,hy,(trial_stream L ..).1,(trial_stream L ..).2] at hr
    exact hr
  intro i hi
  exact (Probe.recover (t := i) (fun j hj => hh _ (hj.trans_lt hi))).1 i (by omega)

theorem bound_clock (hl : Legal p s) (h : ∀ r t, (L.test D).watch.OK r (w.moves s r) t)
    (e : Link g) (t : ℕ) :
    L.size (trace w T s t) e ≤ s.clock (w.link.symm e) t := by
  let m := L.size (trace w T s t) e
  have hm : 1 ≤ m := (L.bound ..).1
  have hm' : m ≤ P := (L.bound ..).2
  let enc (a : Fin m) := Storage.encode (⟨a.val,by omega⟩ : K P)
  let read (x : U g A E P) : Fin m := ⟨min ((x.mail e).val-1) (m-1),by omega⟩
  apply w.quota hl (T.unique e) enc read
  intro r a ha
  apply Fin.ext
  have hr := report (h r t) e
  rw [trace_eq,ha] at hr
  simp only [read,hr,need,enc,pick_encode]
  change min (min (a.val+1) m - 1) (m-1) = a.val
  omega

end Plan

end Branch

end Attainable
end
