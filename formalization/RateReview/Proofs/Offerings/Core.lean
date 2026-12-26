module

public import RateReview.Proofs.Offerings.Spec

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

structure Data (h β : ℚ) (s : Bool) (D : RangeData d) : Prop where
  room : Room d h β
  core : CoreData h β s D

namespace Data
variable (H : Data h β s D)
include H

theorem pos : 0 < β := H.room.2.1.trans H.room.2.2.1
theorem below : (h:ℝ) < β := by exact_mod_cast H.room.2.2.1
theorem small : (β:ℝ) < 1 := by exact_mod_cast H.room.2.2.2
theorem generated : Generated β D.K := H.core.2.2.1
theorem upper : IsUpperSet D.K := H.core.2.1
theorem domain : Space β (extend β D.K) := space H.generated H.room.2.2.2

theorem inside (hi : Included s X) : box d h ∩ interior D.K ⊆ D.U X := by
  have h₁ := H.core.2.2.2.1
  have h₂ := H.core.2.2.2.2
  cases hs : s with
  | false =>
    simp only [hs,Bool.false_eq_true,ite_false] at h₁
    cases X with
    | S => exact (hi.elim (by simp [hs]) fun h => (h rfl).elim)
    | D => exact h₁
    | C => exact h₁.trans h₂.1
    | A => exact (h₁.trans h₂.1).trans h₂.2.1
  | true =>
    simp only [hs,ite_true] at h₁
    cases X with
    | A => exact (((h₁.1.trans h₁.2).trans h₂.1).trans h₂.2.1)
    | C => exact (h₁.1.trans h₁.2).trans h₂.1
    | D => exact h₁.1.trans h₁.2
    | S => exact h₁.1

theorem ofS (hs : s = true) : D.U .S ⊆ D.U X := by
  have h₁ := H.core.2.2.2.1
  simp only [hs,ite_true] at h₁
  have h₂ := H.core.2.2.2.2
  cases X with
  | S => exact Subset.rfl
  | D => exact h₁.2
  | C => exact h₁.2.trans h₂.1
  | A => exact (h₁.2.trans h₂.1).trans h₂.2.1

theorem ofC (hX : X = .C ∨ X = .A) : D.U .C ⊆ D.U X := by
  rcases hX with rfl|rfl
  · exact Subset.rfl
  exact H.core.2.2.2.2.2.1

theorem ofD (hX : X ≠ .S) : D.U .D ⊆ D.U X := by
  have h₂ := H.core.2.2.2.2
  cases X with
  | S => exact (hX rfl).elim
  | D => exact Subset.rfl
  | C => exact h₂.1
  | A => exact h₂.1.trans h₂.2.1

theorem boxed (hs : Included s X) : D.U X ⊆ box d h ∩ D.K := by
  have h₂ := H.core.2.2.2.2
  apply Subset.trans _ h₂.2.2.1
  cases X with
  | A => exact Subset.rfl
  | C => exact h₂.2.1
  | D => exact h₂.1.trans h₂.2.1
  | S => exact H.ofS (hs.resolve_right fun h => h rfl)

theorem location (hx : x ∈ box d h) (i) : x i < β := (hx i).2.trans_lt H.below

theorem tolerance : ∃ t, (β:ℝ) + Attainable.tolerance t * 3 < 1 := by
  obtain ⟨t,ht⟩ := tolerance_small (half_pos (sub_pos.mpr H.small))
  exact ⟨t,by linarith [tolerance_pos t]⟩

end Data

theorem Sound.member (hr : Sound M P R τ h β s D) (H : Data h β s D)
    (hi : Included s X) {T : R.Solver} {u} (hu : Witness M P T τ X x u B)
    (hx : x ∈ box d h) : x ∈ D.U X := by
  let i : Fin d := ⟨0,H.room.1⟩
  by_cases h : x ∈ interior (extend β D.K)
  · exact H.inside hi ⟨hx,back_open (H.location hx i) h⟩
  have hlt := (H.location hx i).trans H.small
  obtain ⟨v,hv,W,hw⟩ := hu.obtain_path H.domain hr.rules h hlt
  rcases hw.limits hlt with ⟨k,hk,_,hl⟩|⟨he,hn⟩
  · exact hr.terminal _ hi _ hx _ (W.accepted hk) (hw.valid k hk)
      (hw.terminal H.domain hr.rules h hk hl) (hw.paid k hk) hl
  exact hr.stream X hi x hx h W.j W.a B W.scene
    ⟨he,fun _ => rfl,fun k => W.accepted (he k),fun k => hw.valid _ (he k),
      fun k => (W.tale.prior (he (k+1)) (Nat.lt_succ_self k)).2,
      hw.cap,fun hX => hu.dominated H.domain hr.rules h (hu.effective hX) hv W he,
      hu.modulus,hn⟩

end Offerings

end Attainable
end
