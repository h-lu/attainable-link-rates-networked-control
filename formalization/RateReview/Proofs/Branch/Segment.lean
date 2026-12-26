module

public import RateReview.Proofs.Branch.Test

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

def Segment (u : ℕ → Option A) (k N : ℕ) (f : ℕ → A) :=
  u k = none ∧ ∀ t < N, u (k+(t+1)) = some (f t)

def Obeys (D : Law S A E) (u : ℕ → Option A) :=
  u 0 = none ∧ ∀ k N f, Segment u k N f → D.Through f N

def launch (u : ℕ → A) : ℕ → Option A
  | 0 => none
  | i+1 => some (u i)

variable {T : Tree g} {D : Law S A E} {L : Plan T A P}
  {k N : ℕ} {f : ℕ → A} [Fintype A]
  {r : Inputs g (K P)} {u : Moves g (U g A E P)}

def stream (r : Inputs g (K P)) (k : ℕ) (v : Site g) : Bits :=
  fun i => digit (r (k+(i+1)) v)

abbrev responses (u : Moves g (U g A E P)) (k : ℕ) (v : Site g) (i : ℕ) :=
  (u (k+(i+1)) v).cell

theorem segment_rule (h : ∀ t, (L.test D).watch.OK r u t)
    (hs : Segment (fun i => (u i T.key).z.1) k N f) (t : ℕ) (ht : t < N) :
    Rule D (f t) (old f (responses u k T.left) t)
      (compareAt (stream r k T.key) (stream r k T.aux) (t+1))
      (responses u k T.left t) (responses u k T.right t).here := by
  simp only [Segment] at hs
  let q := compareAt (stream r k T.key) (stream r k T.aux)
  have hh (i) (hi : i < N) :
      condition T D (f i) (u (k+i)) (u (k+(i+1))) :=
    Plan.info (h _) (hs.2 _ hi)
  have hm (i) (hi : i ≤ N) : memory T (u (k+i)) = q i := by
    induction i with
    | zero =>
      simp only [Nat.add_zero,memory,ite_eq_left hs.1]
      rfl
    | succ i ih =>
      have hr := Plan.report (h (k+(i+1)))
      rw [memory,hs.2 i hi,ite_eq_right (by simp),(hh i hi).1,ih (by omega),
        Plan.digit_copy (e := T.b) (Or.inr (.inl rfl)) hr,
        Plan.digit_copy (e := T.d) (Or.inr (.inr (.inr rfl))) hr,T.ab,T.cd]
      exact (compare_succ ..).symm
  have hp : past T (u (k+t)) = old f (responses u k T.left) t := by
    cases t with
    | zero => rw [past,Nat.add_zero,hs.1]; rfl
    | succ t => rw [past,hs.2 t (by omega)]; rfl
  have hq := hm (t+1) ht
  rw [memory,hs.2 t ht,ite_eq_right (by simp)] at hq
  unfold q at hq
  rw [← hp,← hq]
  exact (hh t ht).2

end Branch

end Attainable
end
