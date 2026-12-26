module

public import RateReview.Proofs.Independent.Fragment

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule

variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}
variable {r R : ℝ} {c : State p → ℕ} {w x : ℕ → State p} {u y : Reports p}

def afterWord (s : Protocol p) (c : State p → ℕ) (R r : ℝ)
    (y : Reports p) (e : Edge p) (n : ℕ) :=
  remember s (profile s c R r) e (history p y e n)

def nextWord (s : Protocol p) (c : State p → ℕ) (R r : ℝ)
    (y : Reports p) (e : Edge p) (n : ℕ) :=
  afterWord s c R r y e n ++ [observed p y e n]

def Advance (s : Protocol p) (c : State p → ℕ) (R r : ℝ)
    (x : ℕ → State p) (y : Reports p) (i : ℕ) :=
  (∀ v, Reading p v (x i v) (y i v)) ∧
  InCube p r (update p (x i) (commands p (compressed s (profile s c R r)) y i)) (x (i+1))

def Raw (s : Protocol p) (c : State p → ℕ) (R r : ℝ)
    (x : ℕ → State p) (y : Reports p) (n : ℕ) :=
  ∀ e, matchesEnd s c e R r x y (n+1) (nextWord s c R r y e n)

def Merged (s : Protocol p) (c : State p → ℕ) (R r : ℝ)
    (x : ℕ → State p) (y : Reports p) (n : ℕ) :=
  ∀ e, matchesEnd s c e R R x y n (afterWord s c R r y e n)

theorem Raw.merge (hp : Valid p) (hc : Fine p (R-r) c)
    (h₀ : Advance s c R r x y 0) (ha : Advance s c R r x y n)
    (hx : x (n+1) ∈ target p) (h : Raw s c R r x y n) :
    Merged s c R r x y (n+1) := by
  intro e
  apply match_profile hp hc h₀.1 hx (h e)
  · simp [afterWord]
  · unfold nextWord afterWord
    rw [hist_add,remember_add,obs_clean hp e ha.1,(shrink_spec s (profile s c R r) e _).2]

theorem switch_part (hp : Valid p) (u y : Reports p) (e : Edge p) (n : ℕ) :
    history p (Function.update u n (y n)) e (n+1) =
      history p u e n ++ [observed p y e n] := by
  rw [hist_add,obs_eq hp,obs_eq hp,Function.update_self]
  congr 1
  refine initial_congr fun i hi => ?_
  rw [obs_eq hp,Function.update_of_ne hi.ne,obs_eq hp]

theorem Merged.extend (hp : IndependentPlant p) (hs : Legal p s) (hn : 1 ≤ n)
    (ha : Advance s c R r x y n) (h : Merged s c R r x y n) : Raw s c R r x y n := by
  intro e
  obtain ⟨w,u,hu,ho,h₁,hc₁,hx,hf⟩ := h e
  let w' := Function.update w (n+1) (x (n+1))
  let u' := Function.update u n (y n)
  have hw : history p u' e (n+1) = nextWord s c R r y e n := by
    rw [switch_part hp.1,hu]; rfl
  refine ⟨w',u',hw,?_,?_,?_,Function.update_self ..,?_⟩
  · rw [obs_eq hp.1,show u' 0 = u 0 from Function.update_of_ne (by omega) ..,
      ← obs_eq hp.1 u e 0]
    exact ho
  · rw [show w' 1 = w 1 from Function.update_of_ne (by omega) ..]
    exact h₁
  · rw [show w' 1 = w 1 from Function.update_of_ne (by omega) ..]
    exact hc₁
  intro i hi hi' v hv
  have hwi : w' i = w i := Function.update_of_ne hi'.ne _ _
  rw [hwi]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with ht | rfl
  · have he : ∀ j ≤ i, u' j = u j := fun j hj => Function.update_of_ne (hj.trans_lt ht).ne _ _
    rw [he i le_rfl,commands_congr he,
      show w' (i+1) = w (i+1) from Function.update_of_ne (by omega) ..,
      ite_eq_right (by omega : i+1 ≠ n+1)]
    simpa using hf i hi ht v hv
  · have hh : commands p s u' i v = commands p (compressed s (profile s c R r)) y i v := by
      rw [command_local hp hv,hw,compressed_cmd _ _ hp hs hv ha.1]; rfl
    rw [hx,show u' i = y i from Function.update_self ..]
    refine ⟨ha.1 v,fun j => ?_⟩
    rw [show w' (i+1) = _ from Function.update_self ..,ite_eq_left rfl]
    simpa only [update,hh] using ha.2 v j

end Independent

end Attainable
end
