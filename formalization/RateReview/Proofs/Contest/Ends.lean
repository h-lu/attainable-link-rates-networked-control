module

public import RateReview.Proofs.Contest.Search

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec

variable {n m k t : ℕ} {u : ℕ → Move}

theorem state_eq {z : ℕ → Store} {t : Tag} (h₀ : z 0 = (n,0,0,[]))
    (hh : ∀ i, z (i+1) = next t (u i) (z i)) (i) :
    (test t).state n u i = z i := by
  induction i with
  | zero => exact h₀.symm
  | succ i ih => rw [Game.state,ih]; exact (hh i).symm

theorem base_extract (h : (test .base).Path n u) : NeverHalts n := by
  have hu (i) : u i = .work := by
    have hv := h i
    revert hv
    cases u i <;> intro hh <;> first | rfl | contradiction
  have he := state_eq (u := u) (z := fun i => (n,0,i,[])) (t := .base)
    rfl (by intro i; rw [hu]; rfl)
  apply (never_iff n).mpr
  intro i
  have hv := h i
  rw [he,hu] at hv
  exact hv

theorem base_play (h : NeverHalts n) : (test .base).Path n (fun _ => .work) := by
  have he := state_eq (u := fun _ => .work) (z := fun i => (n,0,i,[])) (t := .base)
    rfl (fun _ => rfl)
  intro i
  rw [he]
  exact (never_iff n).mp h i

theorem finite_extract (h : (test .finite).Path n u) (hs : combined.Stops u) : halts n := by
  obtain ⟨j,hj⟩ := hs
  have he (i) : ((test .finite).state n u i).1 = n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Game.state]
      cases u i <;> exact ih
  have hv : valid .finite (u j) ((test .finite).state n u j) := h j
  change stops (u j) = true at hj
  obtain ⟨m,k,l,hpos⟩ : ∃ m k l, (test .finite).state n u j = (n,m,k,l) := by
    exact ⟨_,_,_,Prod.ext (he j) rfl⟩
  rw [hpos] at hv
  revert hv hj
  cases u j <;> simp [stops,valid,allowance]
  exact fun h => (halts_iff n).mpr ⟨_,h⟩

theorem finite_play (h : halts n) :
    ∃ u, (test .finite).Path n u ∧ combined.Stops u ∧ ∀ i, basic (u i) := by
  let i := Nat.find ((halts_iff n).mp h)
  let f (k : ℕ) : Move := if k < i then .work else .finish
  let z (k) : Store := (n,0,min k i,[])
  have he (k) : z (k+1) = next .finite (f k) (z k) := by
    by_cases hk : k < i
    · simp [z,f,next,update,hk,min_eq_left hk.le]
    simp [z,f,next,update,hk,min_eq_right (not_lt.mp hk),min_eq_right (by omega : i ≤ k+1)]
  have hp := state_eq (u := f) (t := .finite) (z := z) (n := n) (by simp [z]) he
  refine ⟨f,fun k => ?_,⟨i,by simp [combined,stops,f]⟩,fun k => by unfold f; split <;> simp [basic]⟩
  rw [hp]
  change valid .finite _ _
  by_cases hk : k < i
  · simp only [z,f,hk,ite_true,min_eq_left hk.le]
    exact Nat.find_min ((halts_iff n).mp h) hk
  simp only [z,f,ite_eq_right hk,min_eq_right (not_lt.mp hk)]
  exact Nat.find_spec ((halts_iff n).mp h)

end Contest

end Attainable
end
