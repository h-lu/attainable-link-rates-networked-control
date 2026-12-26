module

public import RateReview.Proofs.Independent.Protocol

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule

variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}
variable {r R : ℝ} {c : State p → ℕ} {w x : ℕ → State p} {u y : Reports p}

/-- A local continuation starts after the first tick. Only the coordinates
incident to this edge are constrained. The last residual has a separate bound. -/
def Fragment (s : Protocol p) (e : Edge p) (R r : ℝ) (n : ℕ)
    (w : ℕ → State p) (u : Reports p) : Prop :=
  ∀ i, 1 ≤ i → i < n → ∀ v, incident p e v →
    Reading p v (w i v) (u i v) ∧ ∀ j,
      |w (i+1) v j - update p (w i) (commands p s u i) v j| ≤ if i+1 = n then r else R

abbrev Tag (p : Plant) (c : State p → ℕ) :=
  Fin (∑ e, alphabet p e) × range c × range c

def profile (s : Protocol p) (c : State p → ℕ) (R r : ℝ)
    (e : Edge p) (l : List ℕ) : Set (Tag p c) :=
  {a | ∃ w u, history p u e l.length = l ∧ observed p u e 0 = a.1.val ∧
    w 1 ∈ target p ∧ c (w 1) = a.2.1.val ∧
    w l.length ∈ target p ∧ c (w l.length) = a.2.2.val ∧
    Fragment s e R r l.length w u}

def matchesEnd (s : Protocol p) (c : State p → ℕ) (e : Edge p) (R r : ℝ)
    (x : ℕ → State p) (y : Reports p) (n : ℕ) (l : List ℕ) :=
  ∃ w u, history p u e n = l ∧ observed p u e 0 = observed p y e 0 ∧
    w 1 ∈ target p ∧ c (w 1) = c (x 1) ∧ w n = x n ∧ Fragment s e R r n w u

theorem coord_le {a b : State p} (h : dist a b ≤ R) (v : Vertex p) (j : Fin (dim p v)) :
    |a v j - b v j| ≤ R := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans ((dist_le_pi_dist _ _ _).trans h)

theorem Fragment.adjust (hf : Fragment s e R r n w u) (hd : dist (x n) (w n) ≤ R-r) :
    Fragment s e R R n (Function.update w n (x n)) u := by
  intro i hi hi' v hv
  obtain ⟨ha,hb⟩ := hf i hi hi' v hv
  rw [Function.update_of_ne hi'.ne]
  refine ⟨ha,fun j => ?_⟩
  specialize hb j
  by_cases ht : i+1 = n
  · rw [ht,ite_eq_left rfl] at hb
    rw [ht,Function.update_self,ite_self]
    exact (abs_sub_le _ (w n v j) _).trans
      ((add_le_add (coord_le hd _ _) hb).trans (by linarith))
  · rw [ite_eq_right ht] at hb
    rw [Function.update_of_ne ht,ite_self]
    exact hb

theorem match_profile (hp : Valid p) (hc : Fine p (R-r) c)
    (h₀ : ∀ v, Reading p v (x 0 v) (y 0 v)) (hx : x n ∈ target p)
    {l k : List ℕ} (h : matchesEnd s c e R r x y n l) (hk : k.length = n)
    (he : profile s c R r e k = profile s c R r e l) :
    matchesEnd s c e R R x y n k := by
  let b : Fin (∑ i, alphabet p i) :=
    ⟨observed p y e 0,by
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f := alphabet p)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
      rw [alphabet_eq hp,obs_eq hp]
      exact (h₀ _).1⟩
  let a : Tag p c := (b,⟨c (x 1),x 1,rfl⟩,⟨c (x n),x n,rfl⟩)
  have ha : a ∈ profile s c R r e k := by
    obtain ⟨w,u,hu,ho,hw,hc',hw',hf⟩ := h
    have hl : l.length = n := hu ▸ hist_length _ _ _ _
    rw [he,profile,mem_ofPred_eq,hl]
    exact ⟨w,u,hu,ho,hw,hc',hw'.symm ▸ hx,congrArg c hw',hf⟩
  rw [profile,mem_ofPred_eq,hk] at ha
  obtain ⟨w,u,hu,ho,hw,hc',hw',hd,hf⟩ := ha
  refine ⟨Function.update w n (x n),u,hu,ho,?_,?_,Function.update_self ..,
    hf.adjust (hc.2 _ hx _ hw' hd.symm)⟩
  · by_cases hn : 1 = n
    · rw [hn,Function.update_self]; exact hx
    · rw [Function.update_of_ne hn]; exact hw
  · by_cases hn : 1 = n
    · rw [hn,Function.update_self]
    · rw [Function.update_of_ne hn]; exact hc'

end Independent

end Attainable
end
