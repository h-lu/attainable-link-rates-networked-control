module

public import RateReview.Proofs.Ternary.Test

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

variable {T : ℕ × List ℕ → Prop} {w : List Bool} {z : List ℕ}

def Balanced (f : Bits) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ a n : ℕ, |total f a n| ≤ n*ε+B

theorem exceeds (hf : Balanced f) (i r) :
    ∃ l : ℕ, ∀ b, |total f b (3^(i+1)*l)| + (r:ℕ) < (l:ℝ) := by
  let s : ℕ := 3^(i+1)
  obtain ⟨B,hB⟩ := hf (1/(2*s)) (by unfold s; positivity)
  obtain ⟨l,hl⟩ := exists_nat_gt (2*(B+r))
  refine ⟨l,fun b => ?_⟩
  have hs : (0:ℝ) < s := by unfold s; positivity
  have he : ((s*l:ℕ):ℝ)*(1/(2*s)) = l/2 := by push_cast; field_simp
  change |total f b (s*l)| + r < (l:ℝ)
  linarith [hB b (s*l)]

theorem level_bound (hf : Balanced f) (x : ℕ → ℕ) (i : ℕ) :
    ∃ c M : ℕ, ∀ N ≥ M, ∀ z, certifies T n (initial f N) z →
      (∀ j < i, table z j = x j) → T (n,initial x i) ∧ table z i < c := by
  obtain ⟨l,hl⟩ := exceeds hf i (reserve x i)
  obtain ⟨q,hq⟩ := ((Finset.range i).finite_toSet.image x).bddAbove
  refine ⟨2*l,3^(i+1)*(2*l+1)+q+l+i+1,?_⟩
  intro N hN z hz he
  have hh := hz i (by rw [length_initial]; omega)
  rw [length_initial] at hh
  have hb : below z i N := by
    intro j hj
    have h : x j ≤ q := hq (mem_image_of_mem _ (Finset.mem_range.mpr hj))
    change table z j < N; rw [he j hj]; omega
  obtain ⟨ht,hw⟩ := hh.resolve_left (not_not.mpr hb)
  rw [initial_congr he] at ht
  refine ⟨ht,?_⟩
  by_contra! h
  unfold evidence at hw
  rw [length_initial,reserve_congr he] at hw
  obtain ⟨b,_,hh,hb⟩ := (hw l (by omega)).resolve_left (not_not.mpr ⟨h,by omega⟩)
  exact (hl b).not_ge ((jump_iff hh).mp hb)

/-- Fix earlier entries on an infinite set of lengths. A long enough prefix
then bounds the next entry, so some value recurs on an infinite subset. -/
theorem path (hf : Balanced f) (h : ∀ N, passes T n (initial f N)) :
    ∃ x : ℕ → ℕ, ∀ i, T (n,initial x i) := by
  choose z _ hz using h
  let X (i) := {w : ℕ → ℕ // ∃ᶠ N in atTop, ∀ j < i, table (z N) j = w j}
  have hh (i) (w : X i) : ∃ v : X (i+1), ∀ j < i, v.val j = w.val j := by
    obtain ⟨c,M,hc⟩ := level_bound (T := T) (n := n) hf w.val i
    have he : ∃ᶠ N in atTop, ∃ u : Fin c, (∀ j < i, table (z N) j = w.val j) ∧
        table (z N) i = u.val :=
      (w.property.and_eventually (eventually_ge_atTop M)).mono fun N hp =>
        ⟨⟨_,(hc N hp.2 (z N) (hz N) hp.1).2⟩,hp.1,rfl⟩
    obtain ⟨u,hu⟩ := frequently_exists.mp he
    refine ⟨⟨Function.update w.val i u.val,hu.mono ?_⟩,fun j hj => Function.update_of_ne hj.ne ..⟩
    intro N hp j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | h'
    · simpa using hp.2
    rw [Function.update_of_ne h'.ne,hp.1 j h']
  choose next hn using hh
  let p : ∀ i, X i := Nat.rec (motive := X)
    ⟨fun _ => 0,Eventually.frequently (.of_forall fun _ _ h' => (Nat.not_lt_zero _ h').elim)⟩ next
  let a (i) := (p (i+1)).val i
  have ha (i) (j) (hj : j < i) : (p i).val j = a j := by
    induction i with
    | zero => omega
    | succ i ih =>
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | h'
      · rfl
      exact (hn i (p i) _ h').trans (ih h')
  refine ⟨a,fun i => ?_⟩
  obtain ⟨_,M,hM⟩ := level_bound (T := T) (n := n) hf a i
  obtain ⟨N,hN,hp⟩ := frequently_atTop.mp (p i).property M
  exact (hM N hN _ (hz N) (fun j hj => (hp j hj).trans (ha i j hj))).1

end Ternary

end Attainable
end
