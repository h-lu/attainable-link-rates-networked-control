module

public import RateReview.Proofs.Gauge.Search

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Gauge
open Effective Grid Storage Score Speed

variable {I J A C : Type} [Fintype I] [Fintype J] {n m k t N : ℕ}
variable {M : Meter I A} {P : Meter J C} {x : V I J} {l : List A} {r : List C}
    {u : ℕ → Op} {h : ℕ → H A C} {i j : ℕ} {δ : ℝ}


structure Track (u : ℕ → Op) (n m : ℕ) (q : ℕ → ℕ) : Prop where
  boot : u (q 0) = .boot
  left : ∀ i < n, u (q (i+1)) = .left
  right : ∀ j < m, u (q (n+j+1)) = .right
  order : ∀ i ≤ n+m, q i < q (i+1)
  wait : ∀ i ≤ n+m, ∀ t, q i < t → t < q (i+1) → u t = .pause
  scan : ∀ t ≥ q (n+m+1), u t = .scan

namespace Track
variable {q : ℕ → ℕ} (ht : Track u n m q)
include ht

theorem first_phase (i) (hi : i ≤ n) :
    Both M P i 0 [] [] (X M P u h (q (i+1))) := by
  induction i with
  | zero =>
    apply waiting _ (ht.order 0 (by omega)) (ht.wait 0 (by omega))
    rw [X,Program.high,ht.boot]
    exact initial M P _ _
  | succ i ih =>
    apply waiting _ (ht.order (i+1) (by omega)) (ht.wait (i+1) (by omega))
    rw [X,Program.high,ht.left i hi,program]
    exact (ih (by omega)).left_step (M.load i)

theorem second_phase (i) (hi : i ≤ m) :
    Both M P n i [] [] (X M P u h (q (n+i+1))) := by
  induction i with
  | zero => exact ht.first_phase n le_rfl
  | succ i ih =>
    rw [← Nat.add_assoc n i 1]
    apply waiting _ (ht.order (n+i+1) (by omega)) (ht.wait (n+i+1) (by omega))
    rw [X,Program.high,ht.right i hi,program]
    exact (ih (by omega)).right_step (P.load i)

theorem loaded (M : Meter I A) (P : Meter J C) : Loaded M P u n m (q (n+m+1)) :=
  ⟨fun _ => ht.second_phase m le_rfl,ht.scan⟩

end Track

def Pass (M : Meter I A) (P : Meter J C) (u : ℕ → Op) (δ : ℝ) :=
  ∀ h t, X M P u h (t+1) none ≤ 7-δ

theorem passes (hw : ∀ t, u t = .seal → δ ≤ 0) (hd : δ ≤ 1)
    (hs : ∀ t, u t = .scan → δ ≤ 0 ∧
      ∃ n m i, Loaded M P u n m i ∧ i ≤ t ∧ ∀ k, M.SafeFor n k ∧ P.SafeFor m k) :
    Pass M P u δ := by
  intro h t
  by_cases he : u t = .scan
  · obtain ⟨h₀,n,m,i,hl,hi,hh⟩ := hs t he
    exact (safe_after hh hl hi).trans (by linarith)
  rw [X,Program.high]
  by_cases hw' : u t = .seal
  · have := hw t hw'
    rw [hw',program,Step.high_boundary]
    change (7:ℝ) ≤ _; linarith
  rw [quiet hw' he]
  linarith

theorem Through.congr {v : ℕ → Op} (hp : Through M P u δ N)
    (he : ∀ i < N, u i = v i) : Through M P v δ N := by
  intro h t ht
  have hh (i) (hi : i ≤ N) : X M P u h i = X M P v h i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [X,X,Program.high,Program.high,he _ hi]
      exact congrArg (fun x => Step.high 0 x (program M P (v i) (h i))) (ih (by omega))
  rw [← hh (t+1) ht]
  exact hp h t ht

end Gauge

end Attainable
end
