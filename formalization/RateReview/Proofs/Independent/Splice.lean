module

public import RateReview.Proofs.Independent.Extend

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule

variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}
variable {r R : ℝ} {c : State p → ℕ} {w x : ℕ → State p} {u y : Reports p}

variable {T : Vertex p → Type} (f : ℕ → ∀ v, T v) (g : Edge p → ℕ → ∀ v, T v)

def splice (i : ℕ) (v : Vertex p) : T v :=
  if i = 0 then f i v else if h : ∃ e, incident p e v then g h.choose i v else f i v

@[simp] theorem splice_zero : splice f g 0 = f 0 := by funext v; simp [splice]

theorem splice_at (hp : IndependentPlant p) (he : incident p e v) (ht : 1 ≤ t) :
    splice f g t v = g e t v := by
  have hv : ∃ a, incident p a v := ⟨e,he⟩
  rw [splice,ite_eq_right (by omega : t ≠ 0),dite_eq_left hv,unique hp hv.choose_spec he]

theorem splice_free (hv : ¬∃ e, incident p e v) (t : ℕ) : splice f g t v = f t v := by
  simp [splice,hv]

theorem initial_command (hp : IndependentPlant p) (hs : Legal p s)
    (U : Edge p → Reports p) (ha : Advance s c R r x y 0) :
    commands p s (splice y U) 0 = commands p (compressed s (profile s c R r)) y 0 := by
  rw [compressed_first _ _ hp hs ha.1]
  apply commands_congr
  intro i hi
  rw [show i = 0 by omega,splice_zero]

theorem initial_depth (hp : IndependentPlant p) (hs : SafeAt p s R) (hr : r ≤ R)
    (hx : x 0 ∈ target p) (ha : Advance s c R r x y 0) : AtDepth p (x 1) := by
  refine hs.2 1 x y hx ?_ 0 (by omega)
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨ha.1,fun v j => ?_⟩
  rw [← compressed_first s (profile s c R r) hp hs.1 ha.1]
  exact (ha.2 v j).trans hr

theorem Raw.depth (hp : IndependentPlant p) (hs : SafeAt p s R) (hr : r ≤ R)
    (hc : Fine p (R-r) c) (hx : x 0 ∈ target p)
    (ha : ∀ i < n+1, Advance s c R r x y i) (h : Raw s c R r x y n) :
    AtDepth p (x (n+1)) := by
  unfold Raw matchesEnd at h
  choose W U hw ho h₁ hcode hx' hf using h
  have ht : x 1 ∈ target p := (initial_depth hp hs hr hx (ha 0 (by omega))).mem hp.1
  have hlast : splice x W (n+1) = x (n+1) := by
    funext v
    by_cases hv : ∃ e, incident p e v
    · rw [splice_at _ _ hp hv.choose_spec (by omega),hx']
    · rw [splice_free _ _ hv]
  have hrep (e : Edge p) : history p (splice y U) e (n+1) = history p (U e) e (n+1) := by
    refine initial_congr fun i _ => ?_
    by_cases hi : i = 0
    · rw [hi,ho e,obs_eq hp.1,splice_zero,obs_eq hp.1]
    · rw [obs_eq hp.1,splice_at _ _ hp (src_inc hp.1 e) (by omega),obs_eq hp.1]
  rw [← hlast]
  apply hs.2 (n+1) (splice x W) (splice y U) (by rwa [splice_zero]) _ n (by omega)
  intro i hi
  have hstep (v : Vertex p) :
      Reading p v (splice x W i v) (splice y U i v) ∧ ∀ j,
      |splice x W (i+1) v j - update p (splice x W i) (commands p s (splice y U) i) v j| ≤ R := by
    by_cases hv : ∃ e, incident p e v
    · obtain ⟨e,he⟩ := hv
      rw [splice_at x W hp he (by omega : 1 ≤ i+1)]
      by_cases hi₀ : i = 0
      · subst i
        rw [splice_zero,splice_zero,initial_command hp hs.1 _ (ha _ hi)]
        refine ⟨(ha _ hi).1 _,fun j => ?_⟩
        have hdist := hc.2 _ (h₁ e) _ ht (hcode e)
        exact (abs_sub_le _ (x 1 v j) _).trans
          ((add_le_add (coord_le hdist _ _) ((ha 0 hi).2 v j)).trans (by linarith))
      · have hpos : 1 ≤ i := by omega
        obtain ⟨hr',hb⟩ := hf e i hpos hi v he
        rw [splice_at _ _ hp he hpos,splice_at _ _ hp he hpos]
        refine ⟨hr',fun j => ?_⟩
        have hbj := (hb j).trans (show (if i+1 = n+1 then r else R) ≤ R by split; exact hr; exact le_rfl)
        simpa only [update,splice_at _ _ hp he hpos,command_hist (s := s) hp he (hrep e) hi] using hbj
    · have hh : ¬atHead p v := by rintro ⟨e,he⟩; exact hv ⟨e,.inr he⟩
      rw [splice_free _ _ hv,splice_free _ _ hv,splice_free _ _ hv]
      refine ⟨(ha i hi).1 _,fun j => ?_⟩
      simpa only [update,splice_free _ _ hv,command_idle hh s,idle_compressed _ _ hh]
        using ((ha i hi).2 v j).trans hr
  exact ⟨fun v => (hstep v).1,fun v => (hstep v).2⟩

end Independent

end Attainable
end
