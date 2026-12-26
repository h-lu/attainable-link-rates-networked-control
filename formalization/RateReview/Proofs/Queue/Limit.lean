module

public import RateReview.Proofs.Queue.Sparse

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

variable {p : ℕ → ℕ} {e : ℕ → Event Symbol}

variable {M : Mission Symbol} (D : M.Solver)

open Rhythm
variable {B : Amount} {S A : Type} {E : Screen S} {R : Law S A E}
    {out : A → Symbol} {u : ℕ → Option A} {f : ℕ → A}

def Occurs (w v : Trace) := ∀ N, ∃ a, ∀ j < N, w (a+j) = v j

theorem Occurs.cap (h : Occurs w v) (hc : Cap (bill w) half B) :
    Cap (bill v) half B := by
  intro k i a l
  obtain ⟨b,hb⟩ := h (a+l)
  rw [block_eq (g := charge (bill w) i) (b := b+a)
    (fun j hj => by simp only [charge,bill,Function.comp_apply,Nat.add_assoc,hb (a+j) (by omega)])]
  exact hc k i _ _

theorem Occurs.exact (h : Occurs w v) (he : Exact n w) : Exact n v := by
  intro k m e hb
  obtain ⟨b,hb'⟩ := h (k+m+2)
  have ht := mode (z' := fun i => w (b+i)) (fun i hi => (hb' i hi).symm) (by omega) hb
  apply he (b+k) m e
  simpa only [block_iff,Nat.add_assoc] using ht

theorem Occurs.good (h : Occurs w v) (hw : Token.good T w) : Token.good T v := by
  apply checked.mpr
  intro N
  obtain ⟨b,hb⟩ := h N
  rw [← initial_congr (f := fun i => w (b+i)) hb]
  exact shift_test hw b N

theorem solid_limit (hc : Cap (bill w) half B) :
    ∃ v, Occurs w v ∧ Solid v := by
  choose k hk using intervals (spare hc)
  obtain ⟨v,hv⟩ := Offer.recurrent fun m t => w (k m+t)
  refine ⟨v,fun N => ?_,fun i => ?_⟩
  · obtain ⟨m,_,hm⟩ := frequently_atTop.mp (hv N) N
    exact ⟨k m,hm⟩
  obtain ⟨m,hm,he⟩ := frequently_atTop.mp (hv (i+1)) (i+1)
  rw [← he i (by omega)]
  exact hk m i hm

theorem path_of (hw : good T w) (he : Exact n w) (hc : Cap (bill w) half B) :
    Ternary.Branch T n := by
  obtain ⟨v,h,hs⟩ := solid_limit hc
  exact branch (h.good hw) hs (h.exact he) (h.cap hc)

end Queue

end Attainable
end
