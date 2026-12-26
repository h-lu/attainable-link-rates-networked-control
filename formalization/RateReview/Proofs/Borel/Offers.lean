module

public import RateReview.Proofs.Borel.Tables

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

open Rhythm Offer Offerings Ledger

variable {α I J A B : Type} [MeasurableSpace α] [Fintype I] [Fintype J]
    {M : Speed.Meter I A} {P : Speed.Meter J B} {R : Menu 4} {x : α → Vec 4}
    {j : ℕ} {a : α → ℕ → ℕ}

theorem issue (T : R.Solver) (ha : Reads a) (hx : ∀ s, 0 ≤ x s)
    (h : ∀ s, Line.Offers M P R .reserve .A (x s) j (a s)) :
    ∃ v, Reads v ∧ ∀ s, (Plan.law T).Plays (v s) ∧
      (controller T M P).Pass 0 (Branch.launch (v s)) 1 ∧
      Achieves .A (transmit T (Branch.launch (v s))) (x s) := by
  choose e h₀ he hs using h
  have hl (s) : R.plan.book.openAt j (a s) = live (e s) := by
    funext k
    change (∀ i < k, done (R.item (note j (a s) i)) = false) = _
    simp only [he,live]
  have hp (s) : R.plan.book.proper j (a s) := fun k hk => h₀ s k (hl s ▸ hk)
  obtain ⟨v,hv,hw⟩ := produce T ha hp
  refine ⟨v,hv,fun s => ?_⟩
  obtain ⟨hg,W,hj,hw,hE⟩ := hw s
  change Play R (Plan.event T ∘ v s) at W
  have h₁ : W.E = live (e s) := hE.trans (hl s)
  have h₂ : ∀ k, W.deal k = e s k := fun k => by rw [Play.deal,Run.x,hj,hw,he]
  have h₃ : ∀ k, W.E k → allowed .reserve (W.deal k) := by
    simp_rw [h₁,h₂]; exact (hs s).ok
  have h₄ : ∀ k, W.E k → ∀ t, Pay M P (W.deal k) t := by
    simp_rw [h₁,h₂]; exact (hs s).cost
  refine ⟨hg,launch_safe hg (W.permits h₃ h₄),?_⟩
  have hh : Achieves .A (output (Plan.event T ∘ v s)) (x s) :=
    (hs s).rates W.scene h₁ (fun k => congrArg Prod.fst (h₂ k)) (by simp)
  apply hh.prepend (m := 1) (hx s)
  intro t
  rw [add_comm]
  exact (Plan.output hg t).symm

end Borel

end Attainable
end
