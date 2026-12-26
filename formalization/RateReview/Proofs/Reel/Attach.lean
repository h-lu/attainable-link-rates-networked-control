module

public import RateReview.Proofs.Reel.Layout

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

variable [Fintype Y] (D : Law S A E) (e : A → Edit Y)

abbrev Command (A Y : Type) := A × Option (Mark Y)

def law : Law (S × State Y) (Command A Y) (E.prod (board Y)) where
  valid c s := D.valid c.1 s.1 ∧ s.2.1.head? = c.2
  apply c s := (D.apply c.1 s.1,shift (e c.1) s.2)
  tests c := ((D.tests c.1).fst _).and (((reads c.2).fst (tape Y)).snd _)
  writes c := (D.writes c.1).prod (shifts c.2 (e c.1))

def state (z : ℕ → Edit Y) : ℕ → State Y
  | 0 => ([],[])
  | i+1 => shift (z i) (state z i)

def run (z : ℕ → Edit Y) (t) := (state z t).1.head?

def emit (e : A → Edit Y) (u : ℕ → A) (t : ℕ) : Command A Y := (u t,run (e ∘ u) t)

theorem position (f : ℕ → Command A Y) (i) : (law D e).state f i =
    (D.state (fun t => (f t).1) i,state (fun t => e (f t).1) i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Law.state,ih]; rfl

theorem valid (f : ℕ → Command A Y) (i) :
    (law D e).valid (f i) ((law D e).state f i) ↔
    D.valid (f i).1 (D.state (fun t => (f t).1) i) ∧
      run (fun t => e (f t).1) i = (f i).2 := by rw [position]; rfl

variable {D e} {u : ℕ → A} {f : ℕ → Command A Y}

theorem plays (e : A → Edit Y) (h : D.Plays u) : (law D e).Plays (emit e u) :=
  fun i => (valid ..).mpr ⟨h i,rfl⟩

theorem extract (h : (law D e).Plays f) :
    D.Plays (fun t => (f t).1) ∧ emit e (fun t => (f t).1) = f := by
  have hv (i) := (valid ..).mp (h i)
  exact ⟨fun i => (hv i).1,funext fun i => Prod.ext rfl (hv i).2⟩

theorem regular_emit [Fintype A] (e : A → Edit Y) (h : D.Plays u) (hu : Regular u) :
    Regular (emit e u) := by
  let := finCode A
  let := finCode (Command A Y)
  let P (z : List (Command A Y) × Command A Y) :=
    (law D e).next z.1 z.2 ∧ z.2.1 = u z.1.length
  have hp : ComputablePred P := conjunction (law D e).pr_next.computablePred
    (preimage (Primrec.eq (α := A)).computablePred
      (((Primrec.dom_finite (@Prod.fst A (Option (Mark Y)))).to_comp.comp .snd).pair
        (hu.code.comp (Primrec.list_length.comp .fst).to_comp)))
  apply Law.unique hp
  intro i c
  change (law D e).next (initial (emit e u) i) c ∧
    c.1 = u (initial (emit e u) i).length ↔ _
  rw [(law D e).next_iff ((plays e h).through _),position,length_initial]
  refine ⟨fun h => Prod.ext h.2 h.1.2.symm,?_⟩
  rintro rfl
  exact ⟨⟨h _,rfl⟩,rfl⟩

end Reel

end Attainable
end
