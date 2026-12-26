module

public import RateReview.Proofs.Probe.Pair

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Probe
open Effective Score Grid

variable {S A : Type} {E : Screen S} (D : Law S A E) {u : ℕ → A} {t : ℕ}

def old (u : ℕ → A) (x : ℕ → View E.X) : ℕ → Option (A × View E.X)
  | 0 => none
  | t+1 => some (u t,x t)

def center (p : Option (A × View E.X)) : E.X := match p with
  | none => E.render E.init 0
  | some (a,x) => D.step a x

structure Rule (a : A) (p : Option (A × View E.X)) (q : Pair) (x : View E.X)
    (y : E.X) : Prop where
  first : x.first = q.origin
  before : q.origin = true → x.left = E.blank
  after : q.last = true → x.right = E.blank
  same : q.same = true → x.here = y
  left : q.left = true → x.left = y
  right : q.right = true → x.right = y
  vertical : x.here = if q.last then E.blank else center D p
  test : D.accept a x

def answer (u : ℕ → A) (b : Bits) (t) :=
  E.view (D.state u t) (cursor b (t+1))

def reply (u : ℕ → A) (b : Bits) (t) := (answer D u b t).here

def Fair (u : ℕ → A) (x : Bits → ℕ → View E.X) (y : Bits → ℕ → E.X) (t : ℕ) :=
  ∀ a b : Bits, Rule D (u t) (old u (x a) t) (compareAt a b (t+1)) (x a t) (y b t)

variable {D}

theorem honest (h : D.Plays u) (t : ℕ) :
    Fair D u (answer D u) (reply D u) t := by
  intro a b
  let i := cursor a (t+1)
  let j := cursor b (t+1)
  have ht := (h.through t).fits
  let z := E.render (D.state u t)
  have hz (k) (hk : t < k) : z k = E.blank := ht k hk
  change Rule D _ _ (label (t+1) i j) (window E.blank z i) (z j)
  constructor
  · rfl
  · simp [label,window]; tauto
  · simp [label,window]; intro he; exact hz _ (by omega)
  · simp [label,window]; exact fun he => congrArg z he
  · simp [label,window]; intro he; simp [← he]
  · simp [label,window]; exact fun he => congrArg z he
  · change z i = if decide (i=t+1) then _ else _
    split
    · next he => exact hz _ (by simp only [decide_eq_true_eq] at he; omega)
    next hne =>
      have hi : i = cursor a t := by
        unfold i at *
        simp only [cursor,update] at hne ⊢
        split <;> simp_all
      rw [hi]
      cases t with
      | zero => rfl
      | succ t => exact (D.advance (h t) _).symm
  · exact (D.accept_iff ..).mp (h t) i

end Probe

end Attainable
end
