module

public import RateReview.Proofs.Speed.Forms

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

variable {X I A : Type} [Fintype I] {V : X → I → ℤ}
  {P Q : X → Prop} {u v : X → ℤ}

namespace Reader
variable (C : Reader X A I)

/-- The second component is the sum of the failed comparisons. -/
abbrev Point (X : Type) := X × ℤ

def move (c : A → X → ℤ) (z : Point X) (a : A) : Point X := (C.push a z.1,z.2 + c a z.1)

def final (f : X → ℤ) (z : Point X) := 1 - (z.2 + f z.1)

def compiled (c : A → X → ℤ) (z : Point X) (a : Option A) : Point X :=
  a.elim (C.load z.1,z.2) (C.move c z)

abbrev codes := quad (Lift C.feature) Prod.snd

variable {c : A → X → ℤ} {f : X → ℤ}

theorem encoded (hc : ∀ a, Quads C.feature (c a)) (a : Option A) (i) :
    Form C.codes (fun z => C.codes (C.compiled c z a) i) := by
  have h (i) : Form (Lift C.feature) (fun z => C.feature (C.compiled c z a).1 i) := by
    cases a with
    | none => exact linear (C.builds _)
    | some a => exact linear (C.acts _ _)
  rcases i with _|⟨i,j⟩
  · cases a
    · exact error_form _ _
    · exact (error_form _ _).add (hc _)
  exact (h i).times (h j)

theorem output (hf : Quads C.feature f) : Form C.codes (final f) :=
  ((linear C.unit).lift (linear C.unit)).sub ((error_form _ _).add hf)

theorem accept (hc : ∀ a x, 0 ≤ c a x) (he : ∀ a x, c a x = 0 ↔ C.allow a x)
    (hf : ∀ x, 0 ≤ f x) (hd : ∀ x, f x = 0 ↔ C.done x) (n t) :
    C.Solves n t ↔ ∃ l : List A, l.length = t ∧
      0 < final f (l.foldl (C.move c) (C.start n,0)) := by
  constructor
  · rintro ⟨y,hw,hy⟩
    have stamp {x z r} (h : C.Walk x z r) :
        ∃ l : List A, l.length = r ∧ l.foldl (C.move c) (x,0) = (z,0) := by
      induction h with
      | refl => exact ⟨[],rfl,rfl⟩
      | add a _ ha ih =>
        obtain ⟨l,hl,hh⟩ := ih
        exact ⟨l++[a],by simp [hl],by simp [List.foldl_append,hh,move,(he ..).mpr ha]⟩
    obtain ⟨l,hl,hh⟩ := stamp hw
    exact ⟨l,hl,by rw [hh]; simp [final,(hd _).mpr hy]⟩
  rintro ⟨l,rfl,h⟩
  have stamp (l : List A) (x : Point X) (hx : 0 ≤ x.2) :
      let y := l.foldl (C.move c) x
      0 ≤ y.2 ∧ (y.2 = 0 → x.2 = 0 ∧ C.Walk x.1 y.1 l.length) := by
    induction l generalizing x with
    | nil => exact ⟨hx,fun he => ⟨he,.refl _⟩⟩
    | cons a l ih =>
      obtain ⟨hn,hh⟩ := ih (C.move c x a) (add_nonneg hx (hc ..))
      refine ⟨hn,fun hy => ?_⟩
      obtain ⟨hz,hz'⟩ := hh hy
      change x.2 + c a x.1 = 0 at hz
      have := hc a x.1
      have h₀ := Walk.add (C := C) a (.refl x.1) ((he ..).mp (by omega : c a x.1 = 0))
      rw [List.length_cons,Nat.add_comm]
      exact ⟨by omega,h₀.trans hz'⟩
  obtain ⟨hn,hh⟩ := stamp l (C.start n,0) le_rfl
  let y := l.foldl (C.move c) (C.start n,0)
  change 1 - (y.2+f y.1) > 0 at h
  have := hf y.1
  change 0 ≤ y.2 at hn
  exact ⟨y.1,(hh (by omega : y.2 = 0)).2,(hd _).mp (by omega)⟩

end Reader

end Speed

end Attainable
end
