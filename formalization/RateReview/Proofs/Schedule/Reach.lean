module

public import RateReview.Proofs.Schedule.Route

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Schedule
open Effective Automata


variable {p : Plant} {d : ℕ} {B : Bank} {P Q : Program} {m q t n : ℕ}

def Trial (p : Plant) (d : ℕ) (P : Program) (r : ℝ) (m : ℕ)
    (x : ℕ → State p) (y : Reports p) : Prop :=
  x 0 ∈ target p ∧ ∀ i < m, (∀ v, Reading p v (x i v) (y i v)) ∧
    InCube p r (update p (x i) (commands p (play p d P) y i)) (x (i+1))

def Arrival (p : Plant) (d : ℕ) (B : Bank) (r : ℝ) (b : ℕ)
    (q : ℕ) (s : Memory p d) (z : State p) : Prop :=
  ∃ m ≤ b, ∃ P, Route B P m q ∧ ∃ x y,
    Trial p d P r m x y ∧ state p d P y m = s ∧ x m = z

variable {x z : State p} {s : Memory p d} {r δ : ℝ} {b : ℕ}

theorem Arrival.mono (h : Arrival p d B r b q s x) (hb : b ≤ n) :
    Arrival p d B r n q s x := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm.trans hb,h⟩

theorem Arrival.start (B : Bank) (hx : x ∈ target p) (r : ℝ) (b : ℕ) (y : Reports p) :
    Arrival p d B r b B.1 (state p d P y 0) x :=
  ⟨0,Nat.zero_le _,P,root B P,fun _ => x,y,⟨hx,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl,rfl⟩

theorem extend_trial {w : ℕ → State p} {u y : Reports p}
    (h : Trial p d P r m w u) (he : state p d P u m = state p d Q y t)
    (hy : ∀ v, Reading p v (w m v) (y t v))
    (hz : InCube p r (update p (w m) (commands p (play p d Q) y t)) z) :
    ∃ P' w' u', (∀ i < m, P' i = P i) ∧ P' m = Q t ∧
      Trial p d P' r (m+1) w' u' ∧ state p d P' u' (m+1) = state p d Q y (t+1) ∧ w' (m+1) = z := by
  let P' := fun i => if i = m then Q t else P i
  let w' := fun i => if i = m+1 then z else w i
  let u' := fun i => if i = m then y t else u i
  have hP (i) (hi : i < m) : P' i = P i := ite_eq_right hi.ne
  have hw (i) (hi : i ≤ m) : w' i = w i := ite_eq_right (by omega)
  have hu (i) (hi : i < m) : u' i = u i := ite_eq_right hi.ne
  have h₁ : P' m = Q t := ite_eq_left rfl
  have h₂ : u' m = y t := ite_eq_left rfl
  have h₃ : w' (m+1) = z := ite_eq_left rfl
  have hstep := step_eq ((state_congr hP hu).trans he) h₁ h₂
  refine ⟨P',w',u',hP,h₁,⟨by rw [hw 0 (Nat.zero_le _)]; exact h.1,?_⟩,hstep.2,h₃⟩
  intro i hi
  rw [hw i (by omega)]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
  · rw [hu _ h',hw _ h',command_eq (Q := P) (z := u)
      (fun j hj => hP _ (by omega)) (fun j hj => hu _ (by omega))]
    exact h.2 i h'
  rw [h₂,h₃,hstep.1]
  exact ⟨hy,hz⟩

theorem Arrival.append {y : Reports p} (h : Arrival p d B r b q (state p d P y t) x)
    {q' : ℕ} (ha : (q,q',P t) ∈ steps B) (hy : ∀ v, Reading p v (x v) (y t v))
    (hz : InCube p r (update p x (commands p (play p d P) y t)) z) :
    Arrival p d B r (b+1) q' (state p d P y (t+1)) z ∧
    (Checked p d B r (b+1) → AtDepth p z) := by
  obtain ⟨m,hm,Q,hQ,w,u,hw,he,rfl⟩ := h
  obtain ⟨R,w',u',hP,hR,ht,hst,hz'⟩ := extend_trial hw he hy hz
  have hr := hQ.snoc (t := q') hP (by rw [hR]; exact ha)
  refine ⟨⟨m+1,by omega,R,hr,w',u',ht,hst,hz'⟩,fun hs => ?_⟩
  rw [← hz']
  exact hs _ (Nat.succ_le_succ hm) _ _ hr w' u' ht.1 ht.2 m (by omega)

def color (p : Plant) (d : ℕ) (B : Bank) :
    Fin (B.1+1) × Memory p d ≃ Fin (capacity p d B) :=
  Fintype.equivFinOfCardEq (by simp [capacity,Memory])

theorem check_sufficient (hp : Valid p) (hB : proper B) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hpack : Packed p (capacity p d B) δ n) (hs : Checked p d B (r+δ) (n+1)) :
    Sound p d B r := by
  intro _ m _ P q hq x y hx hy t ht
  obtain ⟨v,h₀,_,hv⟩ := hq
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_contra hf
    have hlast : ¬ Arrival p d B (r+δ) n (v t) (state p d P y t) (x t) :=
      fun h => hf ((h.append (hv t ht) (hy t ht).1 (fun a j =>
        ((hy t ht).2 a j).trans (le_add_of_nonneg_right hd))).2 hs)
    let R (k i : ℕ) := Arrival p d B (r+δ) k (v i) (state p d P y i) (x i)
    have hex (k : ℕ) : ∃ i, k < n → i < t ∧ R k i ∧ ¬R k (i+1) := by
      by_cases hk : k < n
      · have h0 : R k 0 := by unfold R; rw [h₀]; exact Arrival.start B hx _ _ _
        obtain ⟨i,hi,he⟩ := exit_step (P := R k) h0 (fun h => hlast (h.mono hk.le))
        exact ⟨i,fun _ => ⟨hi,he⟩⟩
      exact ⟨0,fun h => (hk h).elim⟩
    choose a ha using hex
    let c (k : ℕ) := color p d B
      (⟨min B.1 (v (a k+1)),Nat.lt_succ_of_le (min_le_left _ _)⟩,state p d P y (a k+1))
    have hc : initial (fun i => (c i).val) n ∈ words (List.range (capacity p d B)) n :=
      mem_words_initial fun _ _ => List.mem_range.mpr (Fin.isLt _)
    have hm (k : ℕ) (hk : k < n) : x (a k+1) ∈ target p :=
      (ih (a k) (ha k hk).1 ((ha k hk).1.trans ht)).mem hp
    obtain ⟨i,hi,j,hj,he,hx⟩ := hpack _ hc (fun k => x (a k+1)) hm
    rw [getD_initial hi,getD_initial (hj.trans hi)] at he
    have he' := (color p d B).injective (show c i = c j from Fin.ext he)
    have hlt (k) (hk : k < n) : v (a k+1) ≤ B.1 :=
      (hB.bound _ (hv (a k) ((ha k hk).1.trans ht))).2.le
    have heq : v (a i+1) = v (a j+1) := by
      have h := congrArg (fun u => (u.1 : Fin (B.1+1)).val) he'
      simpa only [min_eq_right (hlt _ hi),min_eq_right (hlt _ (hj.trans hi))] using h
    have hmem := congrArg Prod.snd he'
    have hstep := ha j (hj.trans hi)
    have hw := hy (a j) (hstep.1.trans ht)
    have har : Arrival p d B (r+δ) j (v (a j)) (state p d P y (a j)) (x (a j)) := hstep.2.1
    have hh := (har.append (hv _ (hstep.1.trans ht)) hw.1 (redirect hr hd hw.2 hx)).1
    apply (ha i hi).2.2
    unfold R
    change state p d P y (a i+1) = state p d P y (a j+1) at hmem
    rw [heq,hmem]
    exact hh.mono hj

end Schedule

end Attainable
end
