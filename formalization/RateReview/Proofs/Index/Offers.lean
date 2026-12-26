module

public import RateReview.Proofs.Index.Branches

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}

open Scroll Gauge
variable {J Z : Type} [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J Z}


theorem presents (M : Speed.Meter I A) (P : Speed.Meter J Z)
    (h₃ : family j ≠ 3) (h₄ : family j ≠ 4) (ha : ∀ k, test b j (initial x (k+1)))
    (hs : X ≠ .S) (hc : X = .C ∨ X = .D → Computable x) (L : Amount)
    (hl : ∀ m k, L m ≤ k → m ≤ delay j k) (hd : X = .D → Computable L) :
    Presents M P (menu b) τ X (split (real (tag j))) := by
  refine ⟨j,x,quote j,fun k _ => ha k,fun k => page ..,?_,?_,hc,fun h => (hs h).elim,?_⟩
  · intro k _; rw [stage_eq h₃ h₄]; exact fun h => (Bool.false_ne_true h).elim
  · intro k _ t; rw [stage_eq h₃ h₄]; exact fun h => (Bool.false_ne_true h).elim
  intro f S hE hb hfirst
  have he (k) : S.E k := by
    rw [hE]
    intro i _; rw [stage_eq h₃ h₄]
  apply S.rates (L := L) (b := fun _ => 0) (Line.nonneg (small _)) he _
    (fun h => ⟨hfirst h,hd h,.const _⟩)
  intro m k hk _ i
  rw [hb,stage_eq h₃ h₄]
  refine ⟨?_,.inr le_rfl⟩
  change point (stage j k) i ≤ _
  rw [stage_value]
  exact add_le_add le_rfl (Slow.tol_down (by have := hl m k hk; omega))

theorem analytic_high (M : Speed.Meter I A) (P : Speed.Meter J Z) (h : Analytic n) :
    Presents M P (menu b) τ .A (split (real (Nat.pair 0 n))) := by
  obtain ⟨y,hy⟩ := h
  choose g hg using fun k => (Contest.halts_iff _).mp (hy k)
  let x i := Nat.pair (y i) (g i)
  rw [← tag_key 0 n 0]
  apply presents M P (x := x) (by simp) (by simp) _ (by simp) (by simp) id
    (by simp [delay]) (by simp)
  intro k
  rw [path,show chosen x = y from funext fun i => by simp [chosen,x]]
  simp [x,hg]

theorem third_high (M : Speed.Meter I A) (P : Speed.Meter J Z) (h : Contest.Third n) :
    Presents M P (menu b) τ .D (split (real (Nat.pair 2 n))) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx,hk⟩ := c_search (P := fun k m =>
    Contest.done (Contest.slice n (Nat.pair a k)) m)
    (show PrimrecPred (fun z : ℕ × ℕ => Contest.done
      (Contest.slice n (Nat.pair a z.1)) z.2) by fun_prop).computablePred
    (fun k => (Contest.halts_iff _).mp (ha k))
  rw [← tag_key 2 n a]
  exact presents M P (by simp) (by simp) (fun k => (fast ..).mpr (hk k))
    (by simp) (fun _ => hx) id (by simp [delay]) (fun _ => .id)

theorem fourth_high (M : Speed.Meter I A) (P : Speed.Meter J Z) (h : Fourth n) :
    Presents M P (menu b) τ .C (split (real (Nat.pair 1 n))) := by
  obtain ⟨a,ha⟩ := h
  choose l hl using vanishes ha
  rw [← tag_key 1 n a]
  exact presents M P (x := fun _ => 0) (by simp) (by simp) (by simp [test])
    (by simp) (fun _ => .const _) l (by simpa only [delay,family_key,ite_true,instance_key,
      witness_key] using hl) (by simp)

theorem first_high (M : Speed.Meter I A) (P : Speed.Meter J Z) (h : halts n) :
    Presents M P (menu b) τ .S (split (real (Nat.pair 3 n))) := by
  obtain ⟨a,ha⟩ := (Contest.halts_iff n).mp h
  apply Presents.finish M P _ (Line.nonneg (small _)) (j := key 3 n a)
    ((page ..).trans (reserve_eq ..))
  · simp [menu,note,test,ha]
  · exact fun h => (Bool.false_ne_true h).elim
  · exact fun t h => (Bool.false_ne_true h).elim
  · rfl
  change point (bid _) ≤ _
  rw [bid_value,tag_key]

theorem second_high (N : Score.Machine I A (1/4)) (h : Contest.Second n) :
    Presents (convert N) trivialMeter (menu true) .base .S (split (real (Nat.pair 4 n))) := by
  obtain ⟨a,ha⟩ := h
  apply Presents.finish (convert N) trivialMeter _ (Line.nonneg (small _)) (j := key 4 n a)
    ((page ..).trans (base_eq ..))
  · simp [menu,note,test]
  · exact fun _ => rfl
  · intro t _
    exact ⟨(halting N _).mpr ha t,fun _ _ => by simp [trivialMeter,Storage.Row.act,Score.dot]⟩
  · rfl
  change point (bid _) ≤ _
  rw [bid_value,tag_key]

end Index

end Attainable
end
