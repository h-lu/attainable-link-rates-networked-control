module

public import RateReview.Proofs.Fan.Check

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


def HoldsAt (L : Load F A) (D : Law S A E) (r : Inputs g (Link g)) (u : Moves g (U g A E 2)) (t : ℕ) :=
  ∀ a, (u (t+1) F.key).z.1 = some a →
    Rule D a (past F (u t)) (memory L D r u (t+1+1))
      (u (t+1) F.left).cell (u (t+1) F.right).cell.here

theorem init (h : (watch L D).watch.OK r u 0) : (u 0 F.key).z.1 = none := by
  cases he : (u 0 F.key).z.1 with
  | none => rfl
  | some a =>
    obtain ⟨z,hz,_⟩ := (((watch L D).ok ..).mp h).2 a he
    have hh : ((watch L D).record r u 0 F.key).2.1.1 = some (z F.key) := hz _
    rw [Check.old] at hh
    cases hh

theorem reports (h : (watch L D).watch.OK r u t) : Reports L (r t) (u t) :=
  (((watch L D).ok ..).mp h).1

theorem holds (h : (watch L D).watch.OK r u (t+1)) : HoldsAt L D r u t := by
  intro a ha
  obtain ⟨z,hz,hr⟩ := (((watch L D).ok ..).mp h).2 a ha
  have he : z = u t := by
    funext v
    have hv : (record L D r u (t+1) v).2.1.1 = some (z v) := hz v
    by_cases hn : (u (t+1) v).z.1 = none
    · have h' : (watch L D).watch.restart v (u (t+1) v) = true := decide_eq_true hn
      have hh := (watch L D).watch.prior_reset h' ((watch L D).watch.trace r u (t+1))
        (watch L D).watch.top
      have hbad : none = some (z v) := (congrArg Prod.fst hh).symm.trans hv
      contradiction
    exact Option.some.inj (hv.symm.trans (previous _ _ hn))
  have hn : (u (t+1) F.key).z.1 ≠ none := by rw [ha]; simp
  change Rule D a (past F z) ((record L D r u (t+1) F.key).2.1.2.step _ _) _ _ at hr
  rw [he,after _ _ hn] at hr
  rw [advance _ hn]; exact hr

theorem legal (h : ∀ v, (u 0 v).z.1 = none) (hn : ∀ t v, (u (t+1) v).z.1 ≠ none)
    (hr : ∀ t, Reports L (r t) (u t)) (hc : ∀ t, HoldsAt L D r u t) :
    (watch L D).watch.LegalMoves r u := by
  refine ⟨fun v => decide_eq_true (h v),fun t => ((watch L D).ok ..).mpr ⟨hr t,?_⟩⟩
  intro a ha
  change (u t F.key).z.1 = some a at ha
  cases t with
  | zero => rw [h] at ha; contradiction
  | succ t =>
    refine ⟨u t,fun v => previous _ _ (hn t v),?_⟩
    change Rule D a _ ((record L D r u (t+1) F.key).2.1.2.step _ _) _ _
    rw [after _ _ (hn t F.key)]
    have hh := hc t a ha
    rw [advance _ (hn t F.key)] at hh
    exact hh

def read (r : Inputs g (Link g)) (k : ℕ) (F : Fork g) (e : Link g) : Bits :=
  fun i => r (k+(i+1)) F.key e

theorem compares (h : Segment (fun i => (u i F.key).z.1) k N f) (hi : i ≤ N) :
    memory L D r u (k+i+1) =
      compareAt (read r k F F.a) (read r k F F.b) i := by
  simp only [Segment] at h
  induction i with
  | zero => exact reset h.1
  | succ i ih =>
    have hh : (u (k+(i+1)) F.key).z.1 ≠ none := by rw [h.2 i hi]; simp
    rw [advance _ hh,compare_succ,← Nat.add_assoc,ih (by omega)]
    rfl

theorem rule (h : ∀ t, (watch L D).watch.OK r u t)
    (hs : Segment (fun i => (u i F.key).z.1) k N f) (hi : i < N) :
    Rule D (f i) (old f (responses u k F.left) i)
      (compareAt (read r k F F.a) (read r k F F.b) (i+1))
      (responses u k F.left i) (responses u k F.right i).here := by
  have hh := holds (h (k+i+1)) (f i) (hs.2 i hi)
  have hseg := hs
  simp only [Segment] at hs
  have hp : past F (u (k+i)) = old f (responses u k F.left) i := by
    cases i with
    | zero => rw [past,Nat.add_zero,hs.1]; rfl
    | succ i => rw [past,hs.2 i (by omega)]; rfl
  rw [hp,show k+i+1+1=k+(i+1)+1 by omega,compares hseg hi] at hh
  exact hh

end Fan

end Attainable
end
