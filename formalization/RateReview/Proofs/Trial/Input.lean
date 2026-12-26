module

public import RateReview.Proofs.Trial.Program

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Score Storage Slow

variable {I J : Type} [Fintype I] (M : Machine I J (1/4)) {lo : Bool}
  {n l t k m : ℕ} {v : ℕ → Stage} {f : ℕ → Move} {q : ℕ → ℕ} {d : ℝ}

variable {M} {h : ℕ → Private J}


theorem iterated (hv : ∀ i < t, v i = .read) :
    aux (X M lo n v h t) = sample n t ∨ aux (X M lo n v h t) = 0 := by
  induction t with
  | zero => exact .inl (aux₀ _)
  | succ t ih =>
    by_cases hh : (lo && (h t).1) = true
    · right
      rw [X,hv _ (by omega),program,ite_eq_left hh,Step.high_read]
      rfl
    rw [aux_continue (hv _ (by omega)) hh]
    rcases ih (fun i hi => hv i (by omega)) with he|he
    · left; rw [he]; exact funext (slower _ _)
    right; simp [he,Storage.Row.act,dot,Pi.zero_def]

theorem exact_iterated (hv : ∀ i < t, v i = .read) (hh : ∀ i < t, (h i).1 = false) :
    aux (X M lo n v h t) = sample n t := by
  induction t with
  | zero => exact aux₀ _
  | succ t ih =>
    rw [aux_continue (hv _ (by omega)) (by simp [hh t (by omega)]),
      ih (fun i hi => hv _ (by omega)) (fun i hi => hh _ (by omega))]
    exact funext (slower _ _)

theorem Pass.last_read (hp : Pass M true n v d) (hd : 0 ≤ d)
    (hv : ∀ i < 2*n, v i = .read) : v (2*n) ≠ .read := by
  intro he
  let h : ℕ → Private J := fun i => (decide (i = 2*n),none)
  have h' := hp h (2*n+1)
  rw [aux_read he (by simp [h]),exact_iterated hv (by
    intro i hi; simp [h,hi.ne]),checkF] at h'
  linarith [last n]

theorem Pass.length (hp : Pass M true n v d) (hd : 0 ≤ d)
    (hv : ∀ i < l, v i = .read) (hs : v l = .stop) : l = 2*n := by
  rcases lt_trichotomy l (2*n) with hl|hl|hl
  · have hh := hp (fun _ => (false,none)) (l+1)
    rw [aux_stop hs,exact_iterated hv (by intros; rfl),checkT] at hh
    linarith [negative hl]
  · exact hl
  exact False.elim (hp.last_read hd (fun i hi => hv _ (by omega)) (hv _ hl))

theorem bounded_read (hv : ∀ i < l, v i = .read) (hl : lo = true → l = 2*n)
    (ht : t < l) : X M lo n v h (t+1) none ≤ 7-slack n := by
  by_cases hh : (lo && (h t).1) = true
  · obtain ⟨rfl,he⟩ := Bool.and_eq_true_iff.mp hh
    rw [aux_read (hv t ht) he]
    have hk := hl rfl
    rcases iterated (M := M) (lo := true) (n := n) (h := h) (t := t)
        (fun i hi => hv i (by omega)) with ha|ha
    · rw [ha,checkF]; linarith [negative (n := n) (t := t) (by omega),slack_pos n]
    simp [ha,Storage.Row.act,dot]
  rw [X,hv t ht,program,ite_eq_right hh,Step.high_update]
  change 1 ≤ _
  linarith [slack_small n]

theorem bounded_stop (hv : ∀ i < l, v i = .read) (hl : lo = true → l = 2*n)
    (hs : v l = .stop) : X M lo n v h (l+1) none ≤ 7-slack n := by
  cases lo
  · rw [X,hs,program,ite_eq_right Bool.false_ne_true,Step.high_off]
    change 1 ≤ _
    linarith [slack_small n]
  rw [aux_stop hs]
  rcases iterated (M := M) (lo := true) (n := n) (h := h) hv with ha|ha
  · rw [ha,checkT,hl rfl]; linarith [last n,slack_pos n]
  simp [ha,Storage.Row.act,dot]

theorem early (hv : Stages v l f q) (hl : lo = true → l = 2*n) (ht : t ≤ l+1) :
    X M lo n v h t none ≤ 7-slack n := by
  cases t with
  | zero => rw [score₀]; linarith [slack_small n]
  | succ t =>
    rcases (Nat.le_of_succ_le_succ ht).eq_or_lt with rfl|he
    · exact bounded_stop hv.read hl hv.stop
    exact bounded_read hv.read hl he

theorem plain {T} (hv : Stages v l f q) (hl : lo = true → l = 2*n)
    (hp : Plain v l T) (τ) : ∃ d, Wire.Gap τ d ∧ Pass M lo n v d := by
  let w (t) := slack n * tolerance t
  have hw (t) : w t ≤ slack n := by
    apply mul_le_of_le_one_right (slack_pos _).le
    exact (tol_down (Nat.zero_le _)).trans (by simp [tolerance])
  have hpos : 0 < w T := mul_pos (slack_pos _) (tolerance_pos _)
  refine ⟨w T,⟨hpos.le,(hw _).trans (slack_small _),fun _ => hpos⟩,fun h t => ?_⟩
  have hh (i) : X M lo n v h i none ≤ 7-w (min i T) := by
    induction i with
    | zero =>
      exact (early hv hl (Nat.zero_le _)).trans (sub_le_sub_left (hw _) _)
    | succ i ih =>
      rcases le_or_gt i l with he|he
      · exact (early hv hl (by omega)).trans (sub_le_sub_left (hw _) _)
      rcases hp i he with ha|ha|⟨ha,hi⟩
      · rw [X,ha,program,Step.high_pause]
        change 1 ≤ _
        linarith [hw (min (i+1) T),slack_small n]
      · rw [X,ha,program,Step.high_pause]
        change 1 ≤ _
        linarith [hw (min (i+1) T),slack_small n]
      rw [charge ha,min_eq_left hi]
      rw [min_eq_left hi.le] at ih
      unfold w at *
      rw [tol_half]
      linarith
  apply (hh t).trans
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (tol_down (min_le_right _ _))
    (slack_pos _).le) _

theorem Pass.reserve (hp : Pass M lo n v d) (hd : 0 < d) (hv : Stages v l f q) :
    ∃ i, f i ≠ .reserve := by
  by_contra! hf
  let h : ℕ → Private J := fun _ => (false,none)
  apply charge_ends hd (fun i => hp h (q 0+i))
  intro i
  exact charge (hv.endless hf (Nat.le_add_right _ _))

end Trial

end Attainable
end
