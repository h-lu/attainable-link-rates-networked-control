module

public import RateReview.Proofs.Ledger.Prefixes

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

variable {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
  {τ : Attainable.Row}

variable {R : Menu d} {b : Events d} {p : Page}

def Covers (M : Meter I A) (P : Meter J C) (β : ℚ) (K : Set (Vec d))
    (y : Deal d) := ∀ n : ℕ, 0 < n → Pay M P y (n-1) →
      ∃ z ∈ K, ∀ i, n*z i ≤ n*point y.1.1 i +
        (if arm y then fee y * (1-(β:ℝ)) else 0)

def Inside (K : Set (Vec d)) (x : Vec d) (ε : ℝ) :=
  ∃ z ∈ K, ∀ i, z i + ε ≤ x i

structure Rules (M : Meter I A) (P : Meter J C) (R : Menu d) (τ : Attainable.Row)
    (β : ℚ) (K : Set (Vec d)) : Prop where
  paid : ∀ p, R.accept p → allowed τ (R.item p) →
    Covers M P β K (R.item p)
  strict : ∀ k, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1-(β:ℝ) ∧
    ∀ p, R.accept p → allowed τ (R.item p) → done (R.item p) = false →
    p.2.length ≤ k → Inside K (point (R.item p).1.1) ε

theorem Inside.cover {y : Deal d} (h : Inside K (point y.1.1) ε)
    (he : 0 ≤ ε) (hb : (β:ℝ) < 1) : Covers M P β K y := by
  intro n _ _
  obtain ⟨z,hz,hh⟩ := h
  refine ⟨z,hz,fun i => ?_⟩
  have hi : z i ≤ point y.1.1 i := by linarith [hh i]
  apply (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) n)).trans
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact le_rfl

namespace Rules

variable (hs : Space β K) (hr : Rules M P R τ β K) (W : Play R b)
    (hp : Through M P (Offer.actions R b) δ N) (hd : Wire.Gap τ δ)
include hs hr W hp hd

theorem paid_up : Credit K N (bill (output b) 0 N) 0 := by
  suffices Funded W.scene β K N 0 by
    simpa using coverage W.scene hs this (by linarith [hs.room])
  intro k hk hlt n hn
  have h₀ : W.first k < N := hlt
  have hc := hr.paid _ (W.accepted hk) (W.allowed_of_gap hp hd hk h₀.le)
  have hh : 0 ≤ surplus W.scene β 0 k := by
    unfold surplus; split
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hs.room])
    exact le_rfl
  by_cases hn' : n = 0
  · exact ⟨_,hs.contains,by intro; simp [hn',hh]⟩
  change W.first k+n ≤ N at hn
  obtain ⟨z,hz,he⟩ := hc n (by omega) (W.spent hp hd.1 hk (by omega))
  refine ⟨z,hz,fun i => ?_⟩
  rw [mul_zero,add_zero]
  refine (he i).trans (add_le_add le_rfl ?_)
  change (if arm (W.deal k) then _ else _) ≤ _
  split
  · next ha =>
    obtain rfl := (W.armed hk ha).2.2
    rw [surplus,ite_eq_left rfl,sub_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (W.prepay 0).le)
      (by linarith [hs.room])
  exact hh

omit hr in
theorem gain (hN : N = W.first k) (hk : W.E k) {ε : ℝ}
    (hε : ε ≤ 1-(β:ℝ))
    (h : ∀ p, R.accept p → allowed τ (R.item p) → done (R.item p) = false →
      p.2.length ≤ k → Inside K (point (R.item p).1.1) ε) :
    Credit K N (bill (output b) 0 N) (N*ε) := by
  apply coverage W.scene hs _ hε
  intro l hl hlt n _
  have hl' : W.first l < N := hlt
  have hle := W.increasing.lt_iff_lt.mp (hl'.trans_eq hN)
  have hlx : (W.x l).2.length ≤ k := by rw [Run.x,note,length_initial]; omega
  obtain ⟨y,hy,hh⟩ := h _ (W.accepted hl) (W.allowed_of_gap hp hd hl hl'.le)
    (W.tale.prior hk hle).2 hlx
  refine ⟨y,hy,fun i => ?_⟩
  have he : 0 ≤ surplus W.scene β ε l := by
    unfold surplus; split
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact le_rfl
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (hh i) (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right he)

end Rules

end Ledger

end Attainable
end
