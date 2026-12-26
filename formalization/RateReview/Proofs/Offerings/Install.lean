module

public import RateReview.Proofs.Offerings.Nominal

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

theorem install (H : Data h β s D) (en : Bool) (M : Meter I A) (P : Meter J C)
    (hl : s = true → Piece M P en h β s D .S) :
    ∃ R, Uniform en R ∧ Ready M P R .base h β s D := by
  obtain ⟨R,hr,hs,ho⟩ := open_piece H en M P
  obtain ⟨L,hL,hsL,hcL⟩ := a_piece H en M P
  obtain ⟨T,hT,hsT,hcT⟩ := c_piece H en M P
  obtain ⟨V,hV,hsV,hcV⟩ := d_piece H en M P
  have hh : ∃ W, Uniform en W ∧ Sound M P W .base h β s D ∧
      (s = true → ∀ x ∈ D.U .S, Presents M P W .base .S x) := by
    by_cases he : s = true
    · obtain ⟨W,hw,hsW,hcW⟩ := hl he
      exact ⟨W,hw,hsW,fun _ => hcW⟩
    exact ⟨R,hr,hs,fun h => (he h).elim⟩
  obtain ⟨W,hW,hsW,hcW⟩ := hh
  refine ⟨_,hr.combine_of ((hL.combine_of hT).combine_of (hV.combine_of hW)),
    hs.combine_of ((hsL.combine_of hsT).combine_of (hsV.combine_of hsW)),
    fun X x hx => (ho X x hx).left _,?_⟩
  intro X hi x hx
  cases X with
  | A => exact (((hcL x hx).left _).left _).right _
  | C => exact (((hcT x hx).right _).left _).right _
  | D => exact (((hcV x hx).left _).right _).right _
  | S => exact (((hcW (hi.resolve_right (fun h => h rfl)) x hx).right _).right _).right _

theorem install_reserve (hr : Room d h β) (he : SufficientData h β s .reserve D)
    (M : Meter I A) (P : Meter J C) :
    ∃ R, Uniform false R ∧ Ready M P R .base h β s D := by
  apply install ⟨hr,he.1⟩
  rintro rfl
  exact reserve_piece ⟨hr,he.1⟩ M P (he.2 rfl)

theorem install_base (hr : Room d h β) (he : SufficientData h β s .base D)
    (N : Score.Machine I A (1/4)) :
    ∃ J C : Type, ∃ _ : Fintype J, ∃ _ : Fintype C, ∃ P : Meter J C,
      ∃ R, Uniform true R ∧ Ready (convert N) P R .base h β s D := by
  by_cases hs : s = true
  · subst s
    obtain ⟨J,C,hJ,hC,P,hp⟩ := nominal ⟨hr,he.1⟩ N (he.2 rfl)
    exact ⟨J,C,hJ,hC,P,install ⟨hr,he.1⟩ true _ _ (fun _ => hp)⟩
  exact ⟨Unit,Unit,inferInstance,inferInstance,trivialMeter,
    install ⟨hr,he.1⟩ true _ _ (fun h => (hs h).elim)⟩

structure Assembly (h β : ℚ) (s : Bool) (q : Request d) where
  I : Type
  J : Type
  A : Type
  C : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fa : Fintype A]
  [fc : Fintype C]
  M : Meter I A
  P : Meter J C
  R : Menu d
  prescription : Realizes q fun τ D => Data h β s D ∧ Ready M P R τ h β s D
  memory : ∀ D, q = .reserveOnly D → R.en = false

attribute [instance] Assembly.fi Assembly.fj Assembly.fa Assembly.fc

theorem assemble (hr : Room d h β) (q : Request d) (he : Admissible h β s q) :
    Nonempty (Assembly h β s q) := by
  obtain ⟨I,A,hI,hA,_,⟨N⟩⟩ := Score.exists_machine (b := 1/4) (by norm_num)
  cases q with
  | reserveOnly D =>
    have h : SufficientData h β s .reserve D := he
    obtain ⟨R,hu,hR⟩ := install_reserve hr h trivialMeter trivialMeter
    have H := Data.mk hr h.1
    exact ⟨⟨Unit,Unit,Unit,Unit,trivialMeter,trivialMeter,R,
      ⟨⟨H,hR.reserve H hu.1⟩,H,hR⟩,fun _ _ => hu.1⟩⟩
  | baseOnly D =>
    have hd : SufficientData h β s .base D := he
    obtain ⟨J,C,hJ,hC,P,R,_,hR⟩ := install_base hr hd N
    exact ⟨⟨I,J,A,C,convert N,P,R,⟨⟨hr,hd.1⟩,hR⟩,by simp⟩⟩
  | joint D E =>
    obtain ⟨hd,he,hv⟩ := (show SufficientData h β s .base D ∧ SufficientData h β s .reserve E ∧
      Vertical s D E from he)
    obtain ⟨J,C,hJ,hC,P,R,h₁,hR⟩ := install_base hr hd N
    obtain ⟨T,h₂,hT⟩ := install_reserve hr he (convert N) P
    have H := Data.mk hr hd.1
    have L := Data.mk hr he.1
    obtain ⟨h₃,h₄⟩ := hR.joint H hT L h₁ h₂ hv
    exact ⟨⟨I,J,A,C,convert N,P,combine R T,⟨⟨H,h₃⟩,L,h₄⟩,by simp⟩⟩

end Offerings

end Attainable
end
