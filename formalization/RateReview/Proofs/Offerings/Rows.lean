module

public import RateReview.Proofs.Offerings.Combine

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

def Uniform (en : Bool) (R : Menu d) := R.en = en ∧ ∀ w, nom (R.item w) = en

theorem Uniform.combine_of (hr : Uniform en R) (ht : Uniform en T) :
    Uniform en (combine R T) := by
  refine ⟨by simp [combine,hr.1,ht.1],fun w => ?_⟩
  change nom ((select R T w.1).item _) = en
  unfold select; split
  · exact hr.2 _
  exact ht.2 _

theorem Uniform.exclude (hr : Uniform true R) (H : Data h β s D) :
    Sound M P R .reserve h β s D := by
  have hn (w) (h : allowed .reserve (R.item w)) : False := by cases h (hr.2 w)
  refine ⟨⟨fun w _ ho => (hn w ho).elim,fun _ => ⟨1-(β:ℝ),sub_pos.mpr H.small,le_rfl,
    fun w _ ho => (hn w ho).elim⟩⟩,fun _ _ _ _ w _ ho => (hn w ho).elim,?_⟩
  exact fun _ _ _ _ _ _ _ _ _ _ hi => (hn _ (hi.ok 0)).elim

theorem extend_mono (hK : E.K ⊆ D.K) (H : Data h β s D) : extend β E.K ⊆ extend β D.K := by
  intro x hx
  unfold extend at hx
  split at hx
  · exact in_extend (hK hx)
  exact H.domain.upper hx H.domain.contains

theorem Sound.mono (hr : Sound M P R .base h β s E) (H : Data h β s D) (hv : Vertical s D E) :
    Sound M P R τ h β s D := by
  have he := extend_mono hv.1 H
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro w ha _ n hn hp
    obtain ⟨z,hz,hz'⟩ := hr.rules.paid w ha (fun _ => rfl) n hn hp
    exact ⟨_,he hz,hz'⟩
  · intro k
    obtain ⟨ε,hp,hb,hh⟩ := hr.rules.strict k
    refine ⟨ε,hp,hb,fun w ha _ hd hl => ?_⟩
    obtain ⟨z,hz,hz'⟩ := hh w ha (fun _ => rfl) hd hl
    exact ⟨_,he hz,hz'⟩
  · exact fun X hi x hx w ha _ hd hp hl => hv.2 X hi
      (hr.terminal X hi x hx w ha (fun _ => rfl) hd hp hl)
  intro X hi x hx ho j a B f S hh
  exact hv.2 X hi (hr.stream X hi x hx (fun h => ho (interior_mono he h)) j a B S
    { hh with ok := fun _ _ => rfl })

theorem Presents.reserve (hr : Presents M P R .base X x) (he : R.en = false) :
    Presents M P R .reserve X x := by
  obtain ⟨j,a,e,ha,hw,hs⟩ := hr
  refine ⟨j,a,e,ha,hw,{ hs with ok := ?_ }⟩
  intro k hk hn
  rw [← hw] at hn
  have := (R.good _ (ha k hk)).2.1 hn
  simp [he] at this

theorem Ready.reserve (hr : Ready M P R .base h β s D) (H : Data h β s D) (he : R.en = false) :
    Ready M P R .reserve h β s D :=
  ⟨hr.toSound.mono H ⟨Subset.rfl,fun _ _ => Subset.rfl⟩,
    fun X x hx => (hr.open_set X x hx).reserve he,
    fun X hi x hx => (hr.complete X hi x hx).reserve he⟩

theorem Ready.joint (hr : Ready M P R .base h β s D) (H : Data h β s D)
    (ht : Ready M P T .base h β s E) (L : Data h β s E)
    (h₁ : Uniform true R) (h₂ : Uniform false T) (hv : Vertical s D E) :
    Ready M P (combine R T) .base h β s D ∧ Ready M P (combine R T) .reserve h β s E := by
  have hres := ht.reserve L h₂.1
  exact ⟨⟨hr.toSound.combine_of (ht.toSound.mono H hv),
    fun X x hx => (hr.open_set X x hx).left _,
    fun X hi x hx => (hr.complete X hi x hx).left _⟩,
    ⟨(h₁.exclude L).combine_of hres.toSound,
      fun X x hx => (hres.open_set X x hx).right _,
      fun X hi x hx => (hres.complete X hi x hx).right _⟩⟩

end Offerings

end Attainable
end
