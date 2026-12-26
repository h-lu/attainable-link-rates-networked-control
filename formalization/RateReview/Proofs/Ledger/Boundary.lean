module

public import RateReview.Proofs.Ledger.Concatenate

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

variable {D : R.Solver} {u : ℕ → Option (Plan.Cmd D)} {v : ℕ → Plan.Cmd D}
    {B : Amount} {X : Kind}

theorem silent (h : ∀ i, b i = .load) (t) : output b t = none := by
  have hh := Reel.flowing (z := Reel.edit Scroll.update ∘ b) (i := 0) (k := t)
    (by intro s _; rw [Function.comp_apply,h]; simp [Reel.edit])
  rw [zero_add] at hh
  change (Reel.active _ t).head?.map Prod.snd = none
  rw [hh]
  exact Reel.silent t

structure Path (M : Meter I A) (P : Meter J C) (τ : Attainable.Row)
    (X : Kind) (x : Vec d) (B : Amount) (W : Play R b) : Prop where
  cap : Cap (output b) x B
  valid : ∀ k, W.E k → allowed τ (W.deal k)
  paid : ∀ k, W.E k → ∀ t, Pay M P (W.deal k) t
  periodic : X = .S → R.plan.book.game.Stops W.f

namespace Witness

variable (hu : Witness M P D τ X x u B)
include hu

theorem path (h : Repeats u v) (hi : x i < 1) :
    ∃ W : Play R (Plan.event D ∘ v), Path M P τ X x B W := by
  have hp := h.plays hu.obeys
  have hc := h.cost hu.obeys hu.rates
  rcases Plan.recover hp with h₀|⟨W,_,hs⟩
  · exfalso
    apply hi.not_ge
    apply hc.test (m := 0)
    intro n
    simp [blockCost,charge,silent (b := Plan.event D ∘ v) h₀]
  obtain ⟨δ,hd,hp'⟩ := hu.safe
  have hh := h.checks hu.obeys hp'
  exact ⟨W,hc,fun k hk => Play.allowed_of_gap W (hh (W.first k)) hd hk le_rfl,
    fun k hk t => Play.spent W (hh (W.first k+t+1)) hd.1 hk (by omega),
    fun hX => hs (h.periodic (hu.periodic hX))⟩

theorem obtain_path (hs : Space β K) (hr : Rules M P R τ β K)
    (hx : x ∉ interior K) (hi : x i < 1) :
    ∃ v, Repeats u v ∧ ∃ W : Play R (Plan.event D ∘ v), Path M P τ X x B W := by
  obtain ⟨v,hv⟩ := hu.toValidated.repeated hs hr hu.rates hx
  exact ⟨v,hv,hu.path hv hi⟩

end Witness

namespace Path
variable {W : Play R b} (hw : Path M P τ X x B W)
include hw

theorem limits (hi : x i < 1) :
    (∃ k, W.E k ∧ ¬ W.E (k+1) ∧ point (W.deal k).1.1 ≤ x) ∨
    ((∀ k, W.E k) ∧ X ≠ .S) := by
  rcases W.tale.cases with ⟨hn,_⟩|⟨k,hk,hn,_⟩|he
  · exact (hn (W.scene.no_blank hw.cap hi)).elim
  · exact .inl ⟨k,hk,hn,W.scene.final_lower hw.cap hk hn⟩
  exact .inr ⟨he,fun h => W.tale.no_stop he (hw.periodic h)⟩

theorem terminal (hs : Space β K) (hr : Rules M P R τ β K)
    (hx : x ∉ interior K) (hk : W.E k) (ht : point (W.deal k).1.1 ≤ x) :
    done (W.deal k) = true := by
  by_contra! hn
  obtain ⟨ε,hε,_,hh⟩ := hr.strict (W.x k).2.length
  obtain ⟨z,hz,he⟩ := hh _ (W.accepted hk) (hw.valid _ hk) (Bool.eq_false_iff.mpr hn) le_rfl
  exact hx (strict hs.upper hz fun j => (lt_add_of_pos_right _ hε).trans_le
    ((he j).trans (ht j)))

end Path

end Ledger

end Attainable
end
