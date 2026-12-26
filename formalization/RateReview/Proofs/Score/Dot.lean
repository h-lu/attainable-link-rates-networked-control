module

public import RateReview.Proofs.Score.Columns

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


variable {I A : Type} [Fintype I] {b : ℚ}

def dot (w : I → ℚ) (x : I → ℝ) := ∑ i, (w i : ℝ) * x i

@[simp] theorem dot_real (w v : I → ℚ) :
    dot w (fun i => (v i : ℝ)) = ((eval w v : ℚ) : ℝ) := by simp [dot,eval]

theorem dot_mono {w : I → ℚ} (hw : ∀ i, 0 ≤ w i) {x y : I → ℝ} (h : x ≤ y) :
    dot w x ≤ dot w y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Rat.cast_nonneg.mpr (hw i))

theorem dot_offset (w : I → ℚ) (x : I → ℝ) (u : ℝ) :
    dot w (fun i => x i + u) = dot w x + (∑ i, w i : ℚ) * u := by
  simp [dot,mul_add,Finset.sum_add_distrib,Finset.sum_mul]

theorem dot_upper {w : I → ℚ} (hw : ∀ i, 0 ≤ w i) (hb : ∑ i, w i ≤ b)
    {x y : I → ℝ} {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i, x i ≤ y i + ε) :
    dot w x ≤ dot w y + (b:ℝ)*ε := by
  apply (dot_mono hw (y := fun i => y i + ε) h).trans
  rw [dot_offset]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hb) he)

theorem dot_abs {w : I → ℚ} (hw : ∀ i, 0 ≤ w i) (hb : ∑ i, w i ≤ b)
    {x : I → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |x i| ≤ K) :
    |dot w x| ≤ (b:ℝ)*K := by
  calc
    _ ≤ ∑ i, |(w i : ℝ) * x i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, (w i : ℝ) * K := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (Rat.cast_nonneg.mpr (hw i))]
      exact mul_le_mul_of_nonneg_left (h i) (Rat.cast_nonneg.mpr (hw i))
    _ ≤ _ := by rw [← Finset.sum_mul,← Rat.cast_sum]; gcongr

namespace Machine

variable (D : Machine I A (1/4))

def valueQ (D : Machine I A b) (n : ℕ) (l : List A) := feed D.M D.V (tape n l)

def column (D : Machine I A b) (n : ℕ) (l : List A) (i : I) : ℝ := D.valueQ n l i

theorem column_nil (n) (i) : D.column n [] i = (D.initialQ n i : ℝ) := by
  simp [column,valueQ,tape,initialQ]

theorem column_append (n) (l : List A) (a : A) (i : I) :
    D.column n (l++[a]) i = dot (D.M (some a) i) (D.column n l) := by
  rw [column,valueQ,tape,List.map_append,← List.append_assoc,feed_append]
  exact (dot_real _ (D.valueQ n l)).symm

theorem value_abs (l : List (Option A)) (i : I) : |((feed D.M D.V l i : ℚ) : ℝ)| ≤ 1 := by
  induction l using List.reverseRecOn generalizing i with
  | nil => exact_mod_cast D.bounded i
  | append_singleton l a ih =>
    rw [feed_append]
    have h := dot_abs (D.mono a i) (D.rows a i) (by norm_num : (0:ℝ) ≤ 1) ih
    rw [dot_real] at h
    exact h.trans (by norm_num)

theorem column_abs (n : ℕ) (l : List A) (i : I) : |D.column n l i| ≤ 1 :=
  D.value_abs _ _

theorem minus_nonzero : ∃ i, 0 < D.minus i := by
  have h : eval D.minus (D.valueQ 0 []) ≠ 0 :=
    (D.opposite 0 []).trans_ne (neg_ne_zero.mpr (D.strict 0 []))
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,lt_of_le_of_ne (D.minus_nonneg i) (left_ne_zero_of_mul hi).symm⟩

theorem minus_pos (n : ℕ) (hn : ¬ Halts n) (l : List A) :
    0 < dot D.minus (D.column n l) := by
  have h := mt (D.correct n).mp hn
  have hle := le_of_not_gt (fun h' => h ⟨l,h'⟩)
  unfold column valueQ
  rw [dot_real,D.opposite,Rat.cast_pos,neg_pos]
  exact lt_of_le_of_ne hle (D.strict n l)

theorem minus_neg (n : ℕ) (hn : Halts n) :
    ∃ l, dot D.minus (D.column n l) < 0 := by
  obtain ⟨l,hl⟩ := (D.correct n).mpr hn
  exact ⟨l,by unfold column valueQ; rw [dot_real,D.opposite,Rat.cast_neg]; exact neg_neg_of_pos (Rat.cast_pos.mpr hl)⟩

end Machine

end Score

end Attainable
end
