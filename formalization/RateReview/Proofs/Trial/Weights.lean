module

public import RateReview.Proofs.Trial.Input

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


theorem scalar (w : Storage.Row I) (x : I → ℝ) (r) :
    w.act (fun i => x i*r) = w.act x*r := by
  unfold Storage.Row.act dot
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem increment (M : Machine I J (1/4)) (i t) :
    (forward M none i).act (M.column t []) = M.column (t+1) [] i := by
  simp only [Storage.Row.act,forward,Machine.column_nil,Machine.initialQ_succ]
  rw [show M.column t [] = _ from funext (M.column_nil t),dot_real]; rfl

def Scaled (M : Machine I J (1/4)) (k : ℕ) (x : Storage.Vector (Space I)) :=
  ∃ r : ℝ, 0 < r ∧ col x = fun i => M.column k [] i*r

theorem initScale (hv : v t = .beginScore) : Scaled M 0 (X M lo n v h (t+1)) := by
  refine ⟨1,by norm_num,?_⟩
  rw [X,hv,program,Step.high_start]
  funext i
  rw [mul_one,Machine.column_nil]; rfl

theorem moveScale (hv : v t = .plus) (hs : Scaled M k (X M lo n v h t)) :
    Scaled M (k+1) (X M lo n v h (t+1)) := by
  obtain ⟨r,hr,he⟩ := hs
  refine ⟨r,hr,?_⟩
  rw [X,hv,program,feed,Step.high_update]
  funext i
  change (right (forward M none i)).act (Storage.data _) = _
  rw [act_right,he,scalar,increment]

theorem waitScale (hv : v t = .pause) (hs : Scaled M k (X M lo n v h t)) :
    Scaled M k (X M lo n v h (t+1)) := by
  obtain ⟨r,hr,he⟩ := hs
  refine ⟨r/4,by positivity,?_⟩
  rw [X,hv,program,Step.high_pause]
  funext i
  change col (X M lo n v h t) i / 4 = _
  rw [he]; ring

namespace Track
variable (ht : Track v l k q)
include ht
theorem scaled (m : ℕ) (hm : m ≤ k) :
    Scaled M m (X M lo n v h (q (m+1))) := by
  induction m with
  | zero =>
    have hi : ∀ i, q 0+1 ≤ i → i ≤ q (0+1) → Scaled M 0 (X M lo n v h i) := by
      intro i hl hu
      induction i,hl using Nat.le_induction with
      | base => exact initScale ht.start
      | succ i hi ih => exact waitScale (ht.between _ (Nat.zero_le _) i hi hu) (ih (by omega))
    exact hi _ (ht.strict (by omega)) le_rfl
  | succ m ih =>
    have hi : ∀ i, q (m+1)+1 ≤ i → i ≤ q (m+1+1) → Scaled M (m+1) (X M lo n v h i) := by
      intro i hl hu
      induction i,hl using Nat.le_induction with
      | base => exact moveScale (ht.load m hm) (ih (by omega))
      | succ i hi ih => exact waitScale (ht.between _ hm i hi hu) (ih (by omega))
    exact hi _ (ht.strict (by omega)) le_rfl

theorem quiet_score (hi : l < t) (hu : t < q (k+1)) : X M lo n v h (t+1) none = 1 := by
  rcases lt_or_ge t (q 0) with hs|hs
  · rw [X,ht.quiet _ hi hs,program,Step.high_pause]; rfl
  have hex : ∃ i, t < q (i+1) := ⟨k,hu⟩
  let i := Nat.find hex
  have hb : t < q (i+1) := Nat.find_spec hex
  have hm : i ≤ k := Nat.find_min' hex hu
  have hl : q i ≤ t := by
    cases he : i with
    | zero => exact hs
    | succ j => exact not_lt.mp (Nat.find_min hex (by change j < i; omega))
  rcases hl.eq_or_lt with he|hl
  · rw [← he]
    cases hq : i with
    | zero => rw [X,ht.start,program,Step.high_start]; rfl
    | succ j => rw [X,ht.load j (by omega),program,feed,Step.high_update]; rfl
  rw [X,ht.between i hm t hl hb,program,Step.high_pause]; rfl
end Track

end Trial

end Attainable
end
