module

public import RateReview.Proofs.Contest.Witness

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Contest
open Effective Grid Relay Reel Script Nat.Partrec

variable {n m k t : ℕ} {u : ℕ → Move}

def watchword (m k i : ℕ) : Move :=
  if i < m then .work else if i = m then .start else if i ≤ m+k then .load else .watch

def position (n m i : ℕ) : Store :=
  (n,min i m,if i ≤ m then 0 else m+slice n m+1-i+1,[])

theorem watchpos (n m i) :
    (test .nominal).state n (watchword m (slice n m)) i = position n m i := by
  apply state_eq (by simp [position])
  intro j
  simp only [position,watchword]
  split_ifs <;> simp [next,update] <;> try omega
  rw [min_eq_right (by omega : m ≤ j)]; omega

theorem watching (n m) :
    (test .nominal).Path n (watchword m (slice n m)) := by
  intro i
  rw [watchpos]
  change valid _ _ _
  simp only [position,watchword]
  split_ifs <;> simp [valid,allowance] <;> omega

theorem stops_watch (m k) : combined.Stops (watchword m k) :=
  ⟨m+k+1,by simp [watchword,combined,stops,show ¬ m+k+1<m by omega,show m+k+1≠m by omega]⟩

theorem watch_only {k : ℕ} {a b} (hk : 0 < k) (ha : valid .nominal a (n,m,k,[]))
    (hb : valid .nominal b (n,m,k,[])) : a = b := by
  cases a <;> try contradiction
  all_goals cases b <;> try contradiction
  all_goals simp [valid,allowance] at *
  all_goals omega

theorem state_congr {a : Tag} {v} (h : ∀ i < t, u i = v i) :
    (test a).state n u t = (test a).state n v t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Game.state,Game.state,h _ (by omega),ih (fun i hi => h _ (by omega))]

theorem nominal_extract (h : (test .nominal).Path n u) (hs : combined.Stops u) :
    ∃ m, u = watchword m (slice n m) := by
  obtain ⟨t,ht⟩ := hs
  have hex : ∃ i, u i ≠ .work := ⟨t,by intro e; rw [e] at ht; contradiction⟩
  let m := Nat.find hex
  let v := watchword m (slice n m)
  refine ⟨m,funext fun i => ?_⟩
  change u i = v i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he : (test .nominal).state n u i = position n m i :=
      ((state_congr ih).trans (watchpos n m i))
    have hv := h i
    rw [he] at hv
    rcases lt_trichotomy i m with hi|hi|hi
    · rw [not_not.mp (Nat.find_min hex hi)]
      simp [v,watchword,hi]
    · have hn : u i ≠ .work := hi.symm ▸ (show u m ≠ .work from Nat.find_spec hex)
      rw [hi] at hv hn ⊢
      simp only [v,watchword,lt_self_iff_false,ite_false,ite_true]
      revert hv hn
      cases u m <;> simp [position,test,valid,allowance]
    · have hv' := watching n m i
      rw [watchpos] at hv'
      exact watch_only (by simp [hi.not_ge]) hv hv'

end Contest

end Attainable
end
