module

public import RateReview.Proofs.Finite.Packing

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


variable {p : Plant} {s : Protocol p} {M : ℕ}

/-- Arrival by a run of at most b ticks, with both the joint state and the
finite memory fixed. Safety is not included among the arrival conditions. -/
def Reach (T : Tracker s M) (r : ℝ) (b : ℕ) (z : State p) (q : Fin M) : Prop :=
  ∃ (m : ℕ) (x : ℕ → State p) (y : Reports p), m ≤ b ∧
    x 0 ∈ target p ∧ (∀ i < m, (∀ v, Reading p v (x i v) (y i v)) ∧
      InCube p r (update p (x i) (commands p s y i)) (x (i+1))) ∧
    x m = z ∧ T.color y m = q

variable {T : Tracker s M} {x z : State p} {q : Fin M} {r δ : ℝ} {b n : ℕ}

theorem Reach.mono (h : Reach T r b x q) (hb : b ≤ n) : Reach T r n x q := by
  obtain ⟨m,w,y,hm,hs⟩ := h
  exact ⟨m,w,y,hm.trans hb,hs⟩

theorem Reach.start (T : Tracker s M) (hx : x ∈ target p) (r : ℝ) (b : ℕ) (y : Reports p) :
    Reach T r b x (T.color y 0) :=
  ⟨0,fun _ => x,y,Nat.zero_le _,hx,fun _ h => (Nat.not_lt_zero _ h).elim,rfl,rfl⟩

theorem Reach.append (hp : Valid p) (hr : 0 ≤ r) {y : Reports p} {t : ℕ}
    (h : Reach T r b x (T.color y t)) (hy : ∀ v, Reading p v (x v) (y t v))
    (hz : InCube p r (update p x (commands p s y t)) z) :
    Reach T r (b+1) z (T.color y (t+1)) ∧ (SafeThrough p s r (b+1) → AtDepth p z) := by
  obtain ⟨i,w,u,hi,hw,hm,rfl,he⟩ := h
  let a := fun j => if j = i then y t else u j
  let d := fun j => if j = i+1 then z else w j
  have hd (j : ℕ) (hj : j ≤ i) : d j = w j := ite_eq_right (by omega)
  have ha (j : ℕ) (hj : j < i) : a j = u j := ite_eq_right hj.ne
  have hai : a i = y t := ite_eq_left rfl
  have hdi : d (i+1) = z := ite_eq_left rfl
  have hT := T.law a y i t ((T.congr ha).trans he) hai
  have init : d 0 ∈ target p := by rw [hd _ (Nat.zero_le _)]; exact hw
  have run : ∀ j < i+1, (∀ v, Reading p v (d j v) (a j v)) ∧
      InCube p r (update p (d j) (commands p s a j)) (d (j+1)) := by
    intro j hj
    rw [hd j (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
    · rw [ha j h',hd _ h',commands_congr (y := a) (z := u) (fun k hk => ha k (by omega))]
      exact hm j h'
    · rw [hai,hdi,hT.1]
      exact ⟨hy,hz⟩
  refine ⟨⟨i+1,d,a,by omega,init,run,hdi,hT.2⟩,fun hs => ?_⟩
  rw [← hdi]
  exact hs.prefix hp hr (Nat.succ_le_succ hi) d a init run i (by omega)

theorem exit_step {P : ℕ → Prop} (h₀ : P 0) {t : ℕ} (ht : ¬ P t) :
    ∃ i < t, P i ∧ ¬ P (i+1) := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases h : P t
    · exact ⟨t,Nat.lt_succ_self _,h,ht⟩
    obtain ⟨j,hj,he⟩ := ih h
    exact ⟨j,by omega,he⟩

theorem redirect {u : State p} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (h : InCube p r u x) (hd : dist z x ≤ δ) : InCube p (r+δ) u z :=
  (closedBall_cube (add_nonneg hr hδ)).mp
    ((dist_triangle _ x _).trans (by
      rw [add_comm r]
      exact add_le_add hd ((closedBall_cube hr).mpr h)))

/-- A short check with extra slack certifies all horizons. For each arrival
bound take the first exit from its reachable set along the proposed trial.
Two exits with a common label and close states allow the earlier arrival
bound to absorb the later exit by changing just one disturbance. -/
theorem packed_safe (hp : Valid p) (T : Tracker s M) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hpack : Packed p M δ n) (hs : SafeThrough p s (r+δ) (n+1)) :
    ∀ m, SafeThrough p s r m := by
  intro m x y hx hy t ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_contra hf
    have hsum := add_nonneg hr hδ
    have hlast : ¬ Reach T (r+δ) n (x t) (T.color y t) := by
      intro h
      exact hf ((h.append hp hsum (hy t ht).1 (fun v j =>
        ((hy t ht).2 v j).trans (le_add_of_nonneg_right hδ))).2 hs)
    have hex (k : ℕ) : ∃ i, k < n → i < t ∧
        Reach T (r+δ) k (x i) (T.color y i) ∧
        ¬ Reach T (r+δ) k (x (i+1)) (T.color y (i+1)) := by
      by_cases hk : k < n
      · obtain ⟨i,hi,he⟩ := exit_step
          (P := fun j => Reach T (r+δ) k (x j) (T.color y j))
          (Reach.start T hx _ _ y) (fun h => hlast (h.mono hk.le))
        exact ⟨i,fun _ => ⟨hi,he⟩⟩
      exact ⟨0,fun h => (hk h).elim⟩
    choose a ha using hex
    let c := fun k => (T.color y (a k+1)).val
    have hc : initial c n ∈ words (List.range M) n :=
      mem_words_initial fun _ _ => List.mem_range.mpr (Fin.isLt _)
    have hm (k : ℕ) (hk : k < n) : x (a k+1) ∈ target p :=
      (ih (a k) (ha k hk).1 ((ha k hk).1.trans ht)).mem hp
    obtain ⟨i,hi,j,hj,he,hd⟩ := hpack _ hc (fun k => x (a k+1)) hm
    rw [getD_initial hi,getD_initial (hj.trans hi)] at he
    have he' : T.color y (a i+1) = T.color y (a j+1) := Fin.ext he
    have hw := hy (a j) ((ha j (hj.trans hi)).1.trans ht)
    have hr' := ((ha j (hj.trans hi)).2.1.append hp hsum hw.1 (redirect hr hδ hw.2 hd)).1
    apply (ha i hi).2.2
    rw [he']
    exact hr'.mono hj

end Automata

end Attainable
end
