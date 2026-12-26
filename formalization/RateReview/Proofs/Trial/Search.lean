module

public import RateReview.Proofs.Trial.Weights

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


theorem scan (hv : v t = .search) (hh : (h t).2 = none) :
    X M lo n v h (t+1) none = 7 + (positive M).act (col (X M lo n v h t)) ∧
    col (X M lo n v h (t+1)) = 0 := by
  rw [X,hv,program,hh]
  simp [Step.high_read,act_right,Storage.zero,Storage.pair,Pi.zero_def]; rfl

theorem advance {a : J} {w : List J} {r : ℝ}
    (hv : v t = .search) (hh : (h t).2 = some a)
    (he : col (X M lo n v h t) = fun i => M.column k w i*r) :
    X M lo n v h (t+1) none = 1 ∧
    col (X M lo n v h (t+1)) = fun i => M.column k (w++[a]) i*r := by
  rw [X,hv,program,hh]
  dsimp only [feed]
  rw [Step.high_update]
  refine ⟨rfl,?_⟩
  funext i
  change (right (forward M (some a) i)).act (Storage.data _) = _
  rw [act_right,he,scalar,forward_apply]

theorem Pass.search (hp : Pass M lo n v d) (hd : 0 ≤ d) (ht : Track v l k q) :
    NeverHalts k := by
  apply (positive_iff M k).mp
  intro w
  let T := q (k+1)
  let h : ℕ → Private J := fun i => (false,w[i-T]?)
  obtain ⟨r,hr,he⟩ := ht.scaled (M := M) (h := h) (n := n) (lo := lo) k le_rfl
  have hh (i) (hi : i ≤ w.length) : col (X M lo n v h (T+i)) =
      fun j => M.column k (w.take i) j*r := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      rw [← Nat.add_assoc,List.take_succ_eq_append_getElem hi]
      exact (advance (ht.search _ (Nat.le_add_right _ _))
        (by simp [h,T,List.getElem?_eq_getElem hi]) (ih (by omega))).2
  have hc := hp h (T+w.length+1)
  rw [(scan (h := h) (ht.search _ (Nat.le_add_right T w.length)) (by simp [h])).1,
    hh _ le_rfl, List.take_length,scalar] at hc
  exact nonpos_of_mul_nonpos_left (by linarith : (positive M).act (M.column k w)*r ≤ 0) hr

theorem Track.bound (ht : Track v l k q) (hk : NeverHalts k) (hi : q (k+1) ≤ t) :
    X M lo n v h (t+1) none ≤ 7 := by
  have hh (s) (hs : q (k+1) ≤ s) : ∃ (w : List J) (r : ℝ), 0 ≤ r ∧
      col (X M lo n v h s) = fun i => M.column k w i*r := by
    induction s,hs using Nat.le_induction with
    | base =>
      obtain ⟨r,hr,he⟩ := ht.scaled (M := M) (h := h) (n := n) (lo := lo) k le_rfl
      exact ⟨[],r,hr.le,he⟩
    | succ s hs ih =>
      obtain ⟨w,r,hr,he⟩ := ih
      cases hx : (h s).2 with
      | none =>
        refine ⟨[],0,le_rfl,?_⟩
        rw [(scan (ht.search s hs) hx).2]
        simp [Pi.zero_def]
      | some a => exact ⟨_,r,hr,(advance (ht.search s hs) hx he).2⟩
  obtain ⟨w,r,hr,he⟩ := hh t hi
  cases hx : (h t).2 with
  | none =>
    rw [(scan (ht.search t hi) hx).1,he,scalar]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ((positive_iff M k).mpr hk w) hr)
  | some a => rw [(advance (ht.search t hi) hx he).1]; norm_num

theorem safe {b τ} (hv : Stages v l f q) (hl : lo = true → l = 2*n)
    (hs : SafeMode τ b f) : ∃ d, Wire.Gap τ d ∧ Pass M lo n v d := by
  cases hs with
  | basic hh => exact plain hv hl (hv.constant hh) τ
  | charge m => exact plain hv hl (hv.choices (.inl rfl) (m := m) rfl) τ
  | spend m _ => exact plain hv hl (hv.choices (.inr rfl) (m := m) rfl) τ
  | score m k hk hτ =>
    subst τ
    refine ⟨0,by simp [Wire.Gap],fun h t => ?_⟩
    have ht := hv.watching (m := m) (k := k) rfl
    rw [sub_zero]
    cases t with
    | zero => rw [score₀]; norm_num
    | succ t =>
      rcases le_or_gt t l with hi|hi
      · exact (early hv hl (by omega)).trans (sub_le_self _ (slack_pos _).le)
      rcases lt_or_ge t (q (m+(k+1))) with hu|hu
      · rw [ht.quiet_score hi hu]; norm_num
      exact ht.bound hk hu

end Trial

end Attainable
end
