module

public import RateReview.Proofs.Contest.Ends

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec

variable {n m k t : ℕ} {u : ℕ → Move}

inductive Choice : Tag → Move → Prop
  | plus : Choice .plus .reserve
  | extra : Choice .extra .count

namespace Choice
variable {a : Move} {b : Tag} (h : Choice b a)
include h

theorem valid_iff (v n m k) :
    valid b v (n,m,k,[]) ↔ (v=a ∧ k=0) ∨ (v=.work ∧ ¬done (slice n m) k) := by
  cases h <;> cases v <;> simp [valid,allowance]

theorem choose (n m) : next b a (n,m,0,[]) = (n,m+1,0,[]) := by cases h <;> rfl

theorem work (n m k) : next b .work (n,m,k,[]) = (n,m,k+1,[]) := by cases h <;> rfl

theorem extract (hv : (test b).Path n u) (he : ∃ i, u i ≠ a) : Second n := by
  let m := Nat.find he
  have hm : u m ≠ a := Nat.find_spec he
  have hp : (test b).state n u m = (n,m,0,[]) := by
    suffices ∀ i ≤ m, (test b).state n u i = (n,i,0,[]) from this _ le_rfl
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Game.state,ih (by omega),not_not.mp (Nat.find_min he hi)]
      exact h.choose ..
  have hw (k : ℕ) (hs : (test b).state n u (m+k) = (n,m,k,[])) :
      u (m+k) = .work ∧ ¬done (slice n m) k := by
    have hx := hv (m+k)
    rw [hs] at hx
    apply ((h.valid_iff ..).mp hx).resolve_left
    rintro ⟨ha,rfl⟩
    exact hm ha
  refine ⟨m,(never_iff _).mpr (fun k => (hw k ?_).2)⟩
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [← Nat.add_assoc,Game.state,ih,(hw k ih).1]
    exact h.work ..

def choices (a : Move) (m i : ℕ) := if i < m then a else Move.work

theorem build (hm : NeverHalts (slice n m)) : (test b).Path n (choices a m) := by
  let z (i) : Store := (n,min i m,i-m,[])
  have hn (i) : z (i+1) = next b (choices a m i) (z i) := by
    by_cases hi : i < m
    · simp [z,choices,hi,min_eq_left hi.le,show i-m=0 by omega,
        show i+1-m=0 by omega,h.choose]
    · simp [z,choices,hi,min_eq_right (not_lt.mp hi),min_eq_right (by omega : m ≤ i+1),h.work,
        show i+1-m=i-m+1 by omega]
  intro i
  rw [state_eq (n := n) (by simp [z]) hn]
  apply (h.valid_iff ..).mpr
  by_cases hi : i < m
  · exact .inl ⟨ite_eq_left hi,by omega⟩
  exact .inr ⟨ite_eq_right hi,by rw [min_eq_right (not_lt.mp hi)]; exact (never_iff _).mp hm _⟩

end Choice

end Contest

end Attainable
end
