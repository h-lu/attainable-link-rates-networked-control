module

public import RateReview.Proofs.Offerings.Series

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

def Piece (M : Meter I A) (P : Meter J C) (en : Bool) (h β : ℚ)
    (s : Bool) (D : RangeData d) (X : Kind) :=
  ∃ R, Uniform en R ∧ Sound M P R .base h β s D ∧
    ∀ x ∈ D.U X, Presents M P R .base X x

def program (w : Page) : Description.Index := (w.1,w.2.length-1,Name.last w.2)
@[fun_prop] theorem pr_program : Primrec program := by unfold program Name.last; fun_prop

@[simp] theorem program_note (j a k) : program (note j a k) = (j,k,a k) := by simp [program,note]

theorem numbers (H : Data h β s D) (en : Bool) (M : Meter I A) (P : Meter J C)
    (X : Kind) (hX : X = .C ∨ X = .D) {fast : Bool}
    (hfast : X = .D ↔ fast = true)
    (hc : ∃ L : Description d β fast, L.Codes h (D.U X)) :
    Piece M P en h β s D X := by
  obtain ⟨L,hl⟩ := hc
  obtain ⟨F⟩ := L.cuts
  obtain ⟨G⟩ := grant H.generated
  obtain ⟨t,ht⟩ := H.tolerance
  let V : Series d := {
    accept := fun w => Description.select F G t (program w).1 (program w).2.1 (program w).2.2
    band := fun w => Description.stage F t (program w).1 (program w).2.1 (program w).2.2
    ca := Effective.preimage (Description.c_select F G t) pr_program.to_comp
    cb := (Description.c_stage F t).comp pr_program.to_comp
    good := fun _ => Description.good F t ht _ _ _ }
  have hns : X ≠ .S := by rcases hX with rfl|rfl <;> simp
  have hb (j a k) : V.band (note j a k) = Description.stage F t j k (a k) := by
    simp only [V,program_note]
  have ha (j a k) : V.accept (note j a k) ↔ Description.select F G t j k (a k) := by
    simp only [V,program_note]
  refine ⟨_,V.uniform en,V.sound en H t ?_ ?_,?_⟩
  · intro w hw
    obtain ⟨z,hz,he⟩ := Description.licensed F G t H.upper
      (j := (program w).1) (k := (program w).2.1) (a := (program w).2.2) hw
    exact ⟨z,hz,fun i => (add_le_add le_rfl (Slow.tol_down
      (Nat.add_le_add_left (Nat.sub_le w.2.length 1) t))).trans (he i)⟩
  · intro Y hy x hx ho j a he _ B hc f S hw hE hv
    have hp := fun k => (ha j a k).mp (he k)
    have hq := fun k => (hv k).trans (hb j a k)
    have hu := (hl x).mpr ⟨hx,j,Description.eligible F G t hp,Description.lower S hw hE hq hp⟩
    rcases hX with rfl|rfl
    · apply H.ofC _ hu
      cases Y with
      | C => exact .inl rfl
      | A => exact .inr rfl
      | S => exact (hy rfl).elim
      | D =>
        have hf : fast = false := Bool.eq_false_iff.mpr fun h => by cases hfast.mpr h
        exact (Description.excludes S hw hE hq hp hf H.upper ho (hc rfl)).elim
    exact H.ofD hy hu
  intro x hx
  obtain ⟨h',j,hj,he⟩ := (hl x).mp hx
  have hu := (H.boxed (.inr hns) (L.active hl hj h' he)).2
  obtain ⟨a,ha',he'⟩ := Description.choose F G t hj hu
  apply V.presents en M P hns (fun _ => ha') (fun k => (ha j a k).mpr (he' k))
  intro f S hE hv hs
  exact Description.upper S hE (fun k => (hv k).trans (hb j a k)) he
    fun hy => ⟨hs hy,hfast.mp hy⟩

theorem c_piece (H : Data h β s D) (en : Bool) (M : Meter I A) (P : Meter J C) :
    Piece M P en h β s D .C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_⟩ := H.core
  exact numbers H en M P _ (.inl rfl) (by simp) (of_c hc)

theorem d_piece (H : Data h β s D) (en : Bool) (M : Meter I A) (P : Meter J C) :
    Piece M P en h β s D .D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hd⟩ := H.core
  exact numbers H en M P _ (.inr rfl) (by simp) (of_d hd)

end Offerings

end Attainable
end
