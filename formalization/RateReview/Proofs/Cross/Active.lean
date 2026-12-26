module

public import RateReview.Proofs.Cross.Read

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

variable {d : ℕ} {u : ℕ → Bill}

variable [Nonempty U] {W : Channel g Bool U 2 p}
    {tag : U → Pulse} {read : U → Bool}

variable {V : Type}

variable [Fintype A] {L : MovesAt g E A}

variable {v : Token.Trace}

def Chosen (F : Pair g) (r : Inputs g Bool) (d : ℕ) (b : Bool) (k l : ℕ) :=
  start F r d b k = true ∧ ∀ i < l, start F r d b (k+i+1) = false

def Active (F : Pair g) (r : Inputs g Bool) (d k l : ℕ) :=
  ∀ b, Chosen F r d b k l

def query (F : Pair g) (r : Inputs g Bool) (d k : ℕ) (b : Bool) : Bits :=
  fun i => mark F r d b (k+i)

def paired (F : Pair g) (r : Inputs g Bool) (d k l : ℕ) :=
  compareAt (query F r d k false) (query F r d k true) l

theorem next_pair (F : Pair g) (r d k l) : paired F r d k (l+1) =
    (paired F r d k l).step (mark F r d false (k+l)) (mark F r d true (k+l)) :=
  compare_succ ..

theorem Active.before (h : Active F r d k (l+1)) : Active F r d k l :=
  fun b => ⟨(h b).1,fun i hi => (h b).2 i (by omega)⟩

namespace Sequence
variable (hs : Sequence z d N v)
include hs

theorem active (hi : k+l < N) (ha : Active F r d k l) :
    afterStart F z r d (k+l) = some (decide (l=0),paired F r d k l) := by
  induction l with
  | zero =>
    rw [hs.at_start hi,enter,Nat.add_zero,(ha false).1,(ha true).1]
    rfl
  | succ l ih =>
    rw [hs.at_start hi,← Nat.add_assoc,(ha false).2 l (by omega),(ha true).2 l (by omega),
      hs.at_end (by omega),ih (by omega) ha.before,next_pair]
    rfl

omit [Fintype A] in
theorem history (F : Pair g) (L : MovesAt g E A) (hi : k+l < N) :
    (if decide (l=0) then none else past F z L (point d (k+l))) =
      old (fun j => (report F L d false (k+j)).cmd)
        (fun j => (report F L d false (k+j)).cell) l := by
  cases l with
  | zero => rfl
  | succ l =>
    rw [← Nat.add_assoc,hs.after_mark (by omega)]
    rfl

theorem chosen (h₀ : status F z r d = none) (hi : i < N)
    (h : afterStart F z r d i ≠ none) :
    ∃ k l, i = k+l ∧ Active F r d k l := by
  induction i with
  | zero =>
    rw [hs.at_start hi,show atRow d 0 = d by rfl,h₀] at h
    refine ⟨0,0,rfl,fun b => ⟨?_,by simp⟩⟩
    cases b <;> unfold enter at h <;> split_ifs at h <;> first | assumption | contradiction
  | succ i ih =>
    rw [hs.at_start hi,hs.at_end (by omega),enter] at h
    split at h
    · next ha =>
      split at h
      · next hb =>
        exact ⟨i+1,0,rfl,fun b => ⟨by cases b <;> assumption,by simp⟩⟩
      contradiction
    next ha =>
      split at h
      · contradiction
      next hb =>
        obtain ⟨k,l,rfl,hh⟩ := ih (by omega) (fun he => h (by rw [he]; rfl))
        refine ⟨k,l+1,rfl,fun b => ⟨(hh b).1,fun j hj => ?_⟩⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
        · cases b <;> simp_all only [Bool.not_eq_true]
        exact (hh b).2 j hj

end Sequence

end Cross

end Attainable
end
