module

public import RateReview.Proofs.Offerings.Core

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offerings
open Effective Grid Scroll Rhythm Gauge Speed Offer Ledger License Rates

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j k n m : ℕ} {U : Set (Vec d)} {s en : Bool} {D E : RangeData d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
    {R T : Menu d} {a : ℕ → ℕ} {e : ℕ → Deal d} {f : Tape d} {B : Amount}

theorem Presents.run (h : Presents M P R τ X x) (hx : 0 ≤ x) (D : R.Solver) :
    ∃ v, (Plan.law D).Plays v ∧
      (controller D M P).Pass 0 (Branch.launch v) (margin τ) ∧
      (X = .C ∨ X = .D → Regular v) ∧
      (X = .S → PeriodicTail fun t => (v t,(Plan.law D).state v t)) ∧
      Achieves X (transmit D (Branch.launch v)) x := by
  obtain ⟨j,a,e,ha,he,hs⟩ := h
  have hl : R.plan.book.openAt j a = live e := by
    funext k
    change (∀ i < k, done (R.item (note j a i)) = false) = _
    simp only [he,live]
  have hp : R.plan.book.proper j a := fun k hk => ha k (hl ▸ hk)
  obtain ⟨v,hv,W,hj,hw,hE,hc,hp'⟩ := Plan.produce D hp
  change Play R (Plan.event D ∘ v) at W
  have h₁ : W.E = live e := hE.trans hl
  have h₂ : ∀ k, W.deal k = e k := fun k => by rw [Play.deal,Run.x,hj,hw,he]
  have h₃ : ∀ k, W.E k → allowed τ (W.deal k) := by simp_rw [h₁,h₂]; exact hs.ok
  have h₄ : ∀ k, W.E k → ∀ t, Pay M P (W.deal k) t := by simp_rw [h₁,h₂]; exact hs.cost
  refine ⟨v,hv,launch_safe hv (W.permits h₃ h₄),fun hi => hc (hs.effective hi),?_,?_⟩
  · intro hi
    apply hp'
    apply W.end_stops (k := 0)
    · rw [h₁]; exact fun _ h' => (Nat.not_lt_zero _ h').elim
    change done (W.deal 0) = true
    rw [h₂,hs.stops hi]
  have hh : Achieves X (output (Plan.event D ∘ v)) x := by
    apply hs.rates W.scene h₁ (fun k => congrArg Prod.fst (h₂ k))
    intro hi
    have hh := hs.effective (.inr hi)
    exact W.c_first (hw.symm ▸ hh) ((hc hh).map (Plan.event D))
  apply hh.prepend (m := 1) hx
  intro t
  rw [add_comm]
  exact (Plan.output hv t).symm

theorem Presents.finish {w : Deal d} (M : Meter I A) (P : Meter J C)
    (X : Kind) (hx : 0 ≤ x) (h : R.item (note j (fun _ => 0) 0) = w)
    (ha : R.accept (note j (fun _ => 0) 0))
    (ho : allowed τ w) (hh : ∀ t, Pay M P w t)
    (hd : done w = true) (hl : point w.1.1 ≤ x) :
    Presents M P R τ X x := by
  let e k := R.item (note j (fun _ => 0) k)
  have h₀ : e 0 = w := h
  have he (k) : live e k → k = 0 := by
    intro h'
    by_contra! hn
    have h'' := h' 0 (Nat.pos_of_ne_zero hn)
    simp [h₀,hd] at h''
  refine ⟨j,fun _ => 0,e,fun k hk => he k hk ▸ ha,fun _ => rfl,?_,?_,fun _ => .const _,
    fun _ => h₀ ▸ hd,?_⟩
  · intro k hk; rw [he _ hk,h₀]; exact ho
  · intro k hk; rw [he _ hk,h₀]; exact hh
  intro f S hE hb _
  apply S.final_upper (k := 0) hx
  · rw [hE]; exact fun _ h' => (Nat.not_lt_zero _ h').elim
  · rw [hE]; exact fun h' => Nat.one_ne_zero (he _ h')
  rw [hb,h₀]; exact hl

end Offerings

end Attainable
end
