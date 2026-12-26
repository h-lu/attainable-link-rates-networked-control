module

public import RateReview.Proofs.Line.Stream

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Line
open Effective Grid Rhythm Offer Offerings Ledger Universal

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ} {s t r : ℝ}
    {p : Plant} {τ : Attainable.Row} {X : Kind} {v : Vec 4}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R T : Menu 4} {f : Tape 4} {B : Amount}


theorem image_segment (a z) : embed a z ∈ segment :=
  ⟨by linarith [(embed_mem a z).1],by linarith [(embed_mem a z).2]⟩

theorem no_overlap (a z) (ht : t ∈ selectorInterval) : embed a z ≠ t := by
  linarith [(embed_mem a z).2,ht.1]

theorem decode (h : Admits j x) (he : price j x = embed a z) : Has a z (replies x) := by
  have hh := tested_of h
  by_cases hj : j=0
  · subst j
    have hc := unique (b := letters x) (a := weave a z) (u := false) he.symm
    change tested exactTest (letters x) (replies x) at hh
    have hr := reads hh
    rwa [← hc,one_eq,two_eq] at hr
  simp only [price,side,hj,ne_eq,not_false_eq_true,decide_true] at he
  exact (no_overlap _ _ (coord_mem _) he.symm).elim

theorem encode (D : Prefix) (ha : Has a z y) :
    Admits 0 (D.pack (pad (weave a z)) y) ∧
    price 0 (D.pack (pad (weave a z)) y) = embed a z :=
  ⟨D.admits (accepts ha),by rw [price,Prefix.letters_pack]; rfl⟩

theorem choice (h : Admits j x) (he : price j x = chooseAt z) :
    permitted z (answer j) := by
  have hh := tested_of h
  by_cases hj : j=0
  · subst j
    change tested exactTest (letters x) (replies x) at hh
    have hp : price 0 x = embed (one (letters x)) (two (letters x)) :=
      congrArg (coord false) (Universal.format hh)
    exact (no_overlap _ _ (coord_mem (pad z)) (hp.symm.trans he)).elim
  rw [test,ite_eq_right hj] at hh
  have hc : pad z = letters x := by
    apply unique (u := true)
    simpa [price,side,hj,chooseAt] using he.symm
  have hp := Universal.allowed.mp ⟨_,hh⟩
  rwa [← hc,data_pad] at hp

theorem feasible (ht : t ∈ selectorInterval) : ∃ j x, Admits j x ∧ price j x = t := by
  obtain ⟨c,rfl⟩ := coord_onto ht
  obtain ⟨b,hb⟩ := cover (data c)
  obtain ⟨y,hy⟩ := Universal.allowed.mpr hb
  obtain ⟨D⟩ := prefix_exists
  cases b
  · exact ⟨1,_,D.admits hy,by rw [price,Prefix.letters_pack]; rfl⟩
  exact ⟨2,_,D.admits hy,by rw [price,Prefix.letters_pack]; rfl⟩

theorem realizes (a z) : (∃ j x, Admits j x ∧ price j x = embed a z) ↔ V a z := by
  constructor
  · rintro ⟨_,_,h,he⟩
    exact ⟨_,decode h he⟩
  rintro ⟨y,hy⟩
  obtain ⟨D⟩ := prefix_exists
  exact ⟨0,_,encode D hy⟩

end Line

end Attainable
end
