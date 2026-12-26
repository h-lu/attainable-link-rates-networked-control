module

public import RateReview.Proofs.Flow.Segments

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Flow
open Effective QE


open scoped Topology

variable {g : TestGraph} {b : List Fraction}

variable {w : ℕ → Arc g}

def freq (w : ℕ → Arc g) (k n : ℕ) (a : Arc g) := average (hit a w) k n

theorem freq_mem (w : ℕ → Arc g) (k n : ℕ) (hn : 0 < n) : freq w k n ∈ Icc 0 1 :=
  ⟨fun a => average_nonneg (hit_nonneg a w) _ _,fun a => average_le (hit_le a w) _ hn⟩

theorem freq_sum (w : ℕ → Arc g) (k n : ℕ) (c : Arc g → ℝ) :
    ∑ a, freq w k n a * c a = average (fun i => c (w i)) k n := by
  simp only [freq,average,blockCost,div_eq_mul_inv]
  simp only [mul_assoc,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [hit,ite_mul,mul_comm (n : ℝ)⁻¹]

theorem freq_one (w : ℕ → Arc g) (k n : ℕ) (hn : 0 < n) :
    ∑ a, freq w k n a = 1 := by
  simpa [average,blockCost,div_self,hn.ne'] using freq_sum w k n (fun _ => 1)

def delta (v : ℕ) (a : Arc g) : ℝ :=
  (if (endpoints g a).1 = v then 1 else 0) - (if (endpoints g a).2 = v then 1 else 0)

theorem imbalance (hw : Walk g w) (k n : ℕ) (v : ℕ) :
    |∑ a, freq w k n a * delta v a| ≤ 1 / (n : ℝ) := by
  rw [freq_sum,average,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let y (i : ℕ) : ℝ := if (endpoints g (w (k+i))).1 = v then 1 else 0
  have he : blockCost (fun i => delta v (w i)) k n = y 0 - y n := by
    rw [← Finset.sum_range_sub' y n]
    exact Finset.sum_congr rfl fun t _ => by simp only [delta,y,hw.2,Nat.add_assoc]
  rw [he]
  unfold y
  split <;> split <;> norm_num

theorem freq_limit {k n : ℕ → ℕ} {f : Arc g → ℝ}
    (ht : Tendsto (fun i => freq w (k i) (n i)) atTop (𝓝 f)) (c : Arc g → ℝ) :
    Tendsto (fun i => ∑ a, freq w (k i) (n i) a * c a) atTop (𝓝 (∑ a, f a * c a)) :=
  tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.mp ht a).mul_const _

theorem limit_balanced (hw : Walk g w) {k n : ℕ → ℕ} {f : Arc g → ℝ}
    (ht : Tendsto (fun i => freq w (k i) (n i)) atTop (𝓝 f))
    (hn : Tendsto n atTop atTop) (v : ℕ) :
    (∑ a, if (endpoints g a).1 = v then f a else 0) =
    (∑ a, if (endpoints g a).2 = v then f a else 0) := by
  have h := (freq_limit ht (delta v)).abs
  have h' := squeeze_zero (fun _ => abs_nonneg _) (fun i => imbalance hw (k i) (n i) v)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
  have he := abs_eq_zero.mp (tendsto_nhds_unique h h')
  simpa [delta,mul_sub,mul_ite,Finset.sum_sub_distrib,sub_eq_zero] using he

def boundedWalk (w : ℕ → Arc g) (b : List Fraction) :=
  ∀ e : Fin b.length, ∀ y : ℝ, (rat (b.get e) : ℝ) < y →
    ∀ᶠ n in atTop, ∀ k, average (fun i => arcCost g (w i) e.val) k n ≤ y

theorem limit_cost (hw : boundedWalk w b) {k n : ℕ → ℕ} {f : Arc g → ℝ}
    (ht : Tendsto (fun i => freq w (k i) (n i)) atTop (𝓝 f))
    (hn : Tendsto n atTop atTop) (e : Fin b.length) :
    ∑ a, f a * (arcCost g a e.val : ℝ) ≤ rat (b.get e) := by
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := exists_between h
  apply hy'.not_ge
  apply le_of_tendsto (freq_limit ht (fun a => (arcCost g a e.val : ℝ)))
  filter_upwards [hn.eventually (hw e _ hy)] with i hi
  rw [freq_sum]
  exact hi (k i)

theorem circulation_of_walk (hw : Walk g w) (hb : boundedWalk w b) : Circulation g b := by
  obtain ⟨S,L,hf,hL,hh⟩ := minimal_segments w
  let n (i : ℕ) := (i+1)*L
  have hn (i : ℕ) : 0 < n i := Nat.mul_pos (Nat.succ_pos _) hL
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ hL)) tendsto_id
  choose k hk using fun i => hf (n i)
  obtain ⟨f,hm,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (x := fun i => freq w (k i) (n i))
    (fun i => freq_mem _ _ _ (hn _))
  change Tendsto (fun i => freq w ((k ∘ φ) i) ((n ∘ φ) i)) atTop (𝓝 f) at ht
  have hlim := hn'.comp hφ.tendsto_atTop
  refine real_iff.mp ⟨f,hm.1,?_,fun v => limit_balanced hw ht hlim v.val,
    limit_cost hb ht hlim,?_⟩
  · have h : Tendsto (fun i => ∑ a, freq w (k (φ i)) (n (φ i)) a) atTop (𝓝 (∑ a, f a)) :=
      tendsto_finsetSum _ (fun a _ => tendsto_pi_nhds.mp ht a)
    simp_rw [freq_one _ _ _ (hn _)] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have he : (fun a => 0 < f a) = (· ∈ S) := by
      funext a
      apply propext
      have h := tendsto_pi_nhds.mp ht a
      constructor
      · intro ha
        by_contra h'
        exact ha.not_ge (le_of_tendsto h (Eventually.of_forall fun i =>
          (visits_zero h' _ _ (hk (φ i))).le))
      · intro ha
        exact (one_div_pos.mpr (Nat.cast_pos.mpr hL)).trans_le
          (ge_of_tendsto h (Eventually.of_forall fun i =>
            visits_pos hL hh ha _ _ (Nat.succ_pos _) (hk (φ i))))
    rw [he]
    exact support_of_segment hw hf hL hh

end Flow

end Attainable
end
