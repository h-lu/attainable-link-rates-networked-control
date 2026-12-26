module

public import RateReview.Proofs.Merge.Local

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

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}


def raw (F : Join g) (r : Inputs g (K g)) (t : ℕ) (b : Bool) :=
  r t (F.node b) (some (F.port b))

def queries (F : Join g) (r : Inputs g (K g)) (C : Clock) (k : ℕ) (b : Bool) : Bits :=
  fun i => raw F r (k+i*C.span) b

theorem first_pair (hv : Frame.Valid z) (hp : Step F u z) (hb : Block z t a none) :
    pair F u t = label 0 0 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [hp]
    have hh := hv.step t
    have he : z (t+1) = .row ⟨0,C.pos⟩ a none := hb ⟨0,C.pos⟩
    rw [he] at hh
    cases hx : z t with
    | wait l => rfl
    | row j a x =>
      rw [hx,Follows] at hh
      rcases hh with h|h
      · cases h.2.2
      exact (Nat.succ_ne_zero _ h.1.symm).elim

theorem fresh (he : Echo L r u z) (hb : Block z t a x) (b) :
    flag (u t F.sink).mail (F.port b) = raw F r t b := by
  have hh : z t = .row ⟨0,C.pos⟩ a x := hb ⟨0,C.pos⟩
  have hl := L.active (z t) (.inl (by rw [hh]; rfl)) (F.port b) ⟨b,rfl⟩
  have hm := he t _ hl (.inr (by rw [hh]; simp [slot]))
  rw [F.common] at hm
  exact hm

theorem finish (he : Echo L r u z) (hp : Step F u z) (hb : Block z t a x) :
    pair F u (t+C.span) =
      (pair F u t).step (raw F r t false) (raw F r t true) := by
  suffices ∀ i, i < C.span → pair F u (t+i+1) =
      (pair F u t).step (raw F r t false) (raw F r t true) by
    rw [show t+C.span=t+(last C).val+1 by have := end_eq C; omega]
    exact this _ (last C).isLt
  intro i hi
  induction i with
  | zero =>
    rw [hp,show z t = _ from hb ⟨0,hi⟩,advance,ite_eq_left rfl,
      fresh he hb false,fresh he hb true]
  | succ i ih =>
    rw [hp,hb ⟨i+1,hi⟩,advance,ite_eq_right (Nat.succ_ne_zero _),← Nat.add_assoc,ih (by omega)]

theorem compares (hv : Frame.Valid z) (he : Echo L r u z) (hp : Step F u z)
    (hs : Series z k N f) (hi : i < N) :
    (u (k+i*C.span+(last C).val) F.sink).pair =
      compareAt (queries F r C k false) (queries F r C k true) (i+1) := by
  change pair F u (k+i*C.span+(last C).val+1) = _
  rw [Nat.add_assoc _ (last C).val,end_eq,finish he hp (hs i hi),compare_succ]
  suffices hh : pair F u (k+i*C.span) =
      compareAt (queries F r C k false) (queries F r C k true) i by rw [hh]; rfl
  induction i with
  | zero =>
    have h := first_pair hv hp (a := f 0) (hs 0 hi)
    exact h
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,finish he hp (hs i (by omega)),ih (by omega),compare_succ]
    rfl

end Merge

end Attainable
end
