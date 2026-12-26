module

public import RateReview.Proofs.Offerings.Numbers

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

theorem a_piece (H : Data h β s D) (en : Bool) (M : Meter I A) (P : Meter J C) :
    Piece M P en h β s D .A := by
  obtain ⟨_,_,_,_,_,_,_,hu,⟨T,hT,hr⟩,_⟩ := H.core
  obtain ⟨G⟩ := grant H.generated
  obtain ⟨t,ht⟩ := H.tolerance
  obtain ⟨c,rfl⟩ := rat_fraction β
  let V : Series d := {
    accept := fun w => Name.pass T G c t w.2
    band := fun w => steady (Name.cost d c t w.2)
    ca := Effective.preimage (Name.c_pass T G hT c t) .snd
    cb := (show Primrec (steady (d := d)) by unfold steady; fun_prop).to_comp.comp
      ((Name.pr_cost d c t).to_comp.comp .snd)
    good := fun _ => Name.good H.pos ht _ _ }
  refine ⟨_,V.uniform en,V.sound en H t ?_ ?_,?_⟩
  · exact fun w hw => Name.approved H.upper
      (show Name.pass T G c t w.2 from hw)
  · intro Y hy x hx _ j a he hd B _ f S hw hE hv
    have hp : ∀ k, Name.pass T G c t (Attainable.initial a (k+1)) := he
    have hm := Name.immune hp
    cases Y with
    | A => exact Name.recover S hE hv hu hr hw hx H.room.2.2.1 hp
    | C => exact (hm (hd (.inl rfl))).elim
    | D => exact (hm (hd (.inr rfl))).elim
    | S => exact (hy rfl).elim
  intro x hx
  have hk := (H.boxed (.inr (by simp : Kind.A ≠ .S)) hx).2
  obtain ⟨hb,b,z,hn,he⟩ := (hr _).mp hx
  obtain ⟨a,ha,ha'⟩ := Name.choose G t hk (fun i => (H.location hb i).le) hn he
  apply V.presents en M P (j := 0) (a := a) (by simp) (by simp) ha'
  intro f S hE hv _
  exact Name.upper S hE hv ha (by simp)

end Offerings

end Attainable
end
