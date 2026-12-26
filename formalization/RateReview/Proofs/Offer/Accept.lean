module

public import RateReview.Proofs.Offer.Timing
public import RateReview.Proofs.Branch.Suffix

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}


variable {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
  {τ : Attainable.Row} {δ : ℝ}

def allowed (τ : Attainable.Row) (x : Deal d) := nom x = true → τ = .base

def margin : Attainable.Row → ℝ
  | .base => 0
  | .reserve => 1

theorem gap (τ) : Wire.Gap τ (margin τ) := by
  cases τ <;> simp [Wire.Gap,margin]

namespace Play

variable {R : Menu d} {b : Events d} (W : Play R b)

theorem loaded (h₀ : W.E 0) (ha : arm (W.deal 0) = true)
    (M : Meter I A) (P : Meter J C) :
    Loaded M P (actions R b) W.n₀ W.m₀ (W.first 0) :=
  W.at_end ▸ (W.load_track h₀ ha).loaded M P

theorem allowed_of_gap (hp : Through M P (actions R b) δ N) (hd : Wire.Gap τ δ)
    (hk : W.E k) (ht : W.first k ≤ N) : allowed τ (W.deal k) := by
  intro hh
  have hl : W.prior k 0 < N := (W.prior_lt (zero_lt (W.deal k))).trans_le ht
  have hδ := sealed hp hl (W.wall_at hk hh)
  cases τ with
  | base => rfl
  | reserve => exact False.elim (hδ.not_gt (hd.2.2 rfl))

theorem spent (hp : Through M P (actions R b) δ N) (hd : 0 ≤ δ)
    (hk : W.E k) (ht : W.first k+t < N) : Pay M P (W.deal k) t := by
  intro hh
  obtain rfl := (W.armed hk hh).2.2
  exact Gauge.inspect hp hd (W.loaded hk hh M P) ht

theorem permits (ho : ∀ k, W.E k → allowed τ (W.deal k))
    (hs : ∀ k, W.E k → ∀ t, Pay M P (W.deal k) t) :
    Pass M P (actions R b) (margin τ) := by
  apply passes _ (gap _).2.1
  · intro t ht
    obtain ⟨hk,ha,hi⟩ := W.scan_iff.mp ht
    have he := ho _ hk (W.armed hk ha).1
    exact ⟨by rw [he]; exact le_rfl,W.n₀,W.m₀,W.first 0,W.loaded hk ha M P,hi,
      fun i => hs _ hk i ha⟩
  intro t ht
  obtain ⟨k,hk,he⟩ := W.wall_only ht
  rw [ho k hk he]; exact le_rfl

end Play

end Offer

end Attainable
end
