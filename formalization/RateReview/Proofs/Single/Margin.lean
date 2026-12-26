module

public import RateReview.Proofs.Single.Protocol

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score

open Cell

variable {I A : Type} [Fintype I] {g : Net} (D : Machine I A (1/4)) (B : Body I) (L : Link g)

variable {ε d : ℝ} {n : ℕ} {l : List A} {x : Space I}

def Tight (n : ℕ) (ε : ℝ) (l : List A) (x : Space I) :=
  (∀ i, |payload x i| ≤ 4) ∧ ∀ i, payload x i ≤ D.column n l i + 2*ε

def Quiet (x : Space I) := (∀ i, |payload x i| ≤ 4) ∧ ∀ i, payload x i ≤ -(1/2)

theorem row_mass : 0 < ∑ i, (D.minus i : ℝ) := by
  obtain ⟨i,hi⟩ := D.minus_nonzero
  exact Finset.sum_pos' (fun _ _ => Rat.cast_nonneg.mpr (D.minus_nonneg _))
    ⟨i,Finset.mem_univ _,Rat.cast_pos.mpr hi⟩

theorem uniform_gap (hl : dot D.minus (D.column n l) < 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ d → ∀ x,
      Tight D n ε l x ∨ Quiet x → dot D.minus (payload x) ≤ -d := by
  let m := ∑ i, (D.minus i : ℝ)
  let c := dot D.minus (D.column n l)
  have hm : 0 < m := row_mass D
  let d := min 1 (min (-c/2) (m/2))
  have hd : 0 < d := lt_min one_pos (lt_min (by change c < 0 at hl; linarith) (by linarith))
  have hc : d ≤ -c/2 := (min_le_right ..).trans (min_le_left ..)
  have hd' : d ≤ m/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨d,hd,min_le_left ..,fun ε he he' x hx => ?_⟩
  rcases hx with ht|hq
  · have hh := dot_upper D.minus_nonneg D.minus_sum (by linarith : 0 ≤ 2*ε) ht.2
    norm_num at hh
    unfold c at hc
    linarith
  · apply (dot_mono D.minus_nonneg (y := fun _ => -(1/2)) hq.2).trans
    rw [dot,← Finset.sum_mul]
    change m * -(1/2) ≤ -d
    linarith

omit [Fintype I] in
theorem select_slack (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ slack ∧ ε ≤ d ∧ ∀ x : Space I, Last x d ε → B.ok x := by
  obtain ⟨r,hr,h⟩ := B.last d hd hd'
  let ε := min r (min slack d)
  have he : ε ≤ r := min_le_left ..
  refine ⟨ε,lt_min hr (lt_min slack_pos hd),(min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..),fun x hx => h x ?_⟩
  exact ⟨hx.1.trans (by linarith),hx.2.1.trans (by linarith),hx.2.2.1.trans (by linarith),
    hx.2.2.2.1.trans (by linarith),fun i => (hx.2.2.2.2 i).trans (by linarith)⟩

theorem start_bound (he : 0 < ε) (he' : ε ≤ slack)
    (h : ∀ i, |payload x i - (D.column n [] i - 1)| ≤ 1+ε) : Tight D n ε [] x := by
  unfold slack at he'
  constructor <;> intro i
  · obtain ⟨a,b⟩ := abs_le.mp (D.column_abs n [] i)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]
  · linarith [(abs_le.mp (h i)).2]

theorem dot_bound {y : Space I} (h : ∀ i, |payload y i| ≤ 4) (a : Option A) (i : I) :
    |dot (D.M a i) (payload y)| ≤ 1 := by
  simpa using dot_abs (D.mono a i) (D.rows a i) (by norm_num : (0:ℝ) ≤ 4) h

theorem step_bound (he : 0 < ε) (he' : ε ≤ slack) {y : Space I}
    (a : A) (hy : Tight D n ε l y)
    (h : ∀ i, |payload x i - (dot (D.M (some a) i) (payload y) - 1)| ≤ 1+ε) :
    Tight D n ε (l++[a]) x := by
  unfold slack at he'
  constructor <;> intro i
  · obtain ⟨u,v⟩ := abs_le.mp (dot_bound D hy.1 (some a) i)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]
  · rw [Machine.column_append]
    have hi := dot_upper (D.mono (some a) i) (D.rows _ _) (by linarith : 0 ≤ 2*ε) hy.2
    norm_num at hi
    linarith [(abs_le.mp (h i)).2]

omit [Fintype I] in
theorem quiet_bound (he' : ε ≤ slack) (h : ∀ i, |payload x i - (-2)| ≤ 1+ε) : Quiet x := by
  unfold slack at he'
  constructor <;> intro i
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]
  · linarith [(abs_le.mp (h i)).2]

end Single

end Attainable
end
