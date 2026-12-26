module

public import RateReview.Proofs.Storage.Ceiling

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score

variable {I A : Type} [Fintype I] {n : ℕ}
variable (D : Machine I A (1/4))

def forward (a : Option A) (i : I) : Row I := ⟨D.M a i,D.mono a i,D.rows a i⟩

def positive : Row I := ⟨D.plus,D.plus_nonneg,D.plus_sum⟩
def negative : Row I := ⟨D.minus,D.minus_nonneg,D.minus_sum⟩

def beginAt (i : I) : Value where
  val n := D.initialQ n i
  encoded := D.initial_coded i
  unit n := by rw [← Machine.column_nil]; exact D.column_abs _ _ _

def biased (i : I) : Value where
  val n := D.initialQ n i * (1/2) + 1/2
  encoded := ((D.initial_coded i).mul (coded_const _)).add (coded_const _)
  unit n := by
    push_cast
    rw [← Machine.column_nil,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (D.column_abs n [] i)
    constructor <;> linarith

def shifted (n : ℕ) (l : List A) (i : I) := D.column n l i * (1/2) + 1/2

theorem shifted_nonneg (n l) : 0 ≤ shifted D n l := by
  intro i
  change (0:ℝ) ≤ D.column n l i * (1/2) + 1/2
  linarith [(abs_le.mp (D.column_abs n l i)).1]

theorem half (w : Row I) (x : I → ℝ) :
    w.act (fun i => x i * (1/2)) = w.act x * (1/2) := by
  unfold Row.act dot
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem biased_start (n) (x : Vector I) :
    Step.high n x (.start (biased D)) = pair 1 (shifted D n []) := by
  rw [Step.high_start]
  congr 1
  funext i
  simp [shifted,biased,Machine.column_nil]

theorem beginAt_start (n) (x : Vector I) :
    Step.high n x (.start (beginAt D)) = pair 1 (D.column n []) := by
  rw [Step.high_start]
  congr 1
  funext i
  rw [Machine.column_nil]; rfl

theorem forward_apply (n l) (a : A) (i) :
    (forward D (some a) i).act (D.column n l) = D.column n (l++[a]) i :=
  (D.column_append _ _ _ _).symm

theorem shifted_apply (n l) (a : A) (i) :
    (forward D (some a) i).act (fun j => shifted D n l j - 1/2) + 1/2 =
      shifted D n (l++[a]) i := by
  simp only [shifted,add_sub_cancel_right,half,forward_apply]

def threshold : Value where
  val _ := (∑ i, D.minus i) * (1/2)
  encoded := coded_const _
  unit n := by
    rw [abs_le]
    have h : (0:ℚ) ≤ ∑ i, D.minus i := Finset.sum_nonneg (fun _ _ => D.minus_nonneg _)
    have h' := D.minus_sum
    norm_cast
    norm_num
    constructor <;> linarith

theorem threshold_pos (n) : 0 < ((threshold D).val n : ℝ) := by
  obtain ⟨i,hi⟩ := D.minus_nonzero
  have h := Finset.sum_pos' (s := Finset.univ) (fun j _ => D.minus_nonneg j)
    ⟨i,Finset.mem_univ _,hi⟩
  rw [Rat.cast_pos]
  exact mul_pos h (by norm_num)

theorem shifted_test (n l) :
    (negative D).act (shifted D n l) - ((threshold D).val n : ℝ) =
    dot D.minus (D.column n l) * (1/2) := by
  have h := half (negative D) (D.column n l)
  unfold shifted Row.act
  rw [dot_offset]
  simp only [negative,threshold,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    add_sub_cancel_right]
  exact h

theorem positive_iff (n) :
    (∀ l, (positive D).act (D.column n l) ≤ 0) ↔ NeverHalts n := by
  have hn (l) : (positive D).act (D.column n l) = ((eval D.plus (D.valueQ n l) : ℚ) : ℝ) :=
    dot_real ..
  simp only [hn,Rat.cast_nonpos]
  change _ ↔ ¬ Halts n
  rw [← D.correct]
  simp [Machine.valueQ]

theorem negative_iff (n) :
    (∃ l, (negative D).act (shifted D n l) < ((threshold D).val n : ℝ)) ↔ Halts n := by
  refine ⟨?_,?_⟩
  · rintro ⟨l,hl⟩
    by_contra hn
    have h := D.minus_pos n hn l
    linarith [shifted_test D n l]
  · intro h
    obtain ⟨l,hl⟩ := D.minus_neg n h
    exact ⟨l,by linarith [shifted_test D n l]⟩

end Storage

end Attainable
end
