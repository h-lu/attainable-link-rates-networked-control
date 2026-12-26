module

public import RateReview.Proofs.Scroll.Run
public import RateReview.Proofs.Reel.Build

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {Y : Type} [Primcodable Y] [Fintype Y]

open Book


namespace Run
variable {R : Plan Y} {b : ℕ → Event (Key Y)} (W : Run R b) {i k t : ℕ}

theorem locate {y : Glyph Y} (he : W.f i = press y) :
    ∃ k, W.E k ∧
      ((∃ r, ∃ hr : r < (R.prelude (W.x k)).length,
        i = W.base k+r ∧ Start (R.prelude (W.x k))[r] = y) ∨
       (W.write k ≤ i ∧ i < W.change k ∧ ∃ x, Draw x = y) ∨
       (i = W.change k ∧ Flip (R.arm (W.x k)) = y) ∨
       y = Rest) := by
  obtain ⟨k,hk,r,hr,rfl,hy⟩ := W.tale.locate he
  change r < (R.line (W.x k)).length at hr
  change (R.line (W.x k))[r] = y at hy
  change W.f (W.base k+r) = _ at he
  refine ⟨k,hk,?_⟩
  rcases lt_or_ge r (R.prelude (W.x k)).length with h|h
  · exact .inl ⟨r,h,rfl,(R.at_setup _ h).symm.trans hy⟩
  right
  rcases lt_trichotomy r (R.pos (W.x k)) with hl|hs|hl
  · left
    refine ⟨Nat.add_le_add_left h _,Nat.add_lt_add_left hl _,?_⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Plan.pos] at hl
    rw [R.at_write _ (by rw [List.length_reverse]; omega)] at hy
    exact ⟨_,hy⟩
  · subst r; exact .inr (.inl ⟨rfl,(R.at_flip _).symm.trans hy⟩)
  exact .inr (.inr (hy.symm.trans (R.at_rest _ _ hl)))

theorem flip_at {z} (he : W.f i = press (Flip z)) :
    ∃ k, W.E k ∧ i = W.change k ∧ R.arm (W.x k) = z := by
  obtain ⟨k,hk,h⟩ := W.locate he
  simp [Start,Draw,Flip,Rest] at h
  exact ⟨k,hk,h⟩

theorem start_at {z} (he : W.f i = press (Start z)) :
    ∃ k, W.E k ∧ ∃ r, ∃ hr : r < (R.prelude (W.x k)).length,
      i = W.base k+r ∧ (R.prelude (W.x k))[r] = z := by
  obtain ⟨k,hk,h⟩ := W.locate he
  simp [Start,Draw,Flip,Rest] at h
  obtain ⟨r,hi,hr,he⟩ := h
  exact ⟨k,hk,r,hr,hi,he⟩

theorem changed (he : update (W.f i) = .install) :
    ∃ k, W.E k ∧ i = W.change k := by
  rcases h : W.f i with (_|(_|(_|(x|x|z)))) <;> simp [h,update] at he
  obtain ⟨k,hk,hi,_⟩ := W.flip_at h
  exact ⟨k,hk,hi⟩

theorem edits (he : update (W.f i) ≠ .idle) :
    ∃ k, W.E k ∧ W.write k ≤ i ∧ i ≤ W.change k := by
  rcases h : W.f i with (_|(_|(_|(x|x|z)))) <;> simp [h,update] at he
  · obtain ⟨k,hk,hx⟩ := W.locate h
    simp [Start,Draw,Flip,Rest] at hx
    exact ⟨k,hk,hx.1,hx.2.le⟩
  obtain ⟨k,hk,hi,_⟩ := W.flip_at h
  exact ⟨k,hk,by rw [hi,write,change,Plan.pos]; omega,hi.le⟩

theorem reset (hk : W.E k) : fresh (edit update ∘ b) (W.first k) = [] := by
  have hh : (edit update ∘ b) (W.p (W.change k)) = .install := by
    rw [Function.comp_apply,W.time.atTime,W.flip hk]; rfl
  rw [fresh,first,installed hh]

theorem clean (hk : W.E k) : fresh (edit update ∘ b) (W.p (W.write k)) = [] := by
  let u := if k = 0 then 0 else W.first (k-1)
  have hh : fresh (edit update ∘ b) u = [] := by
    unfold u
    split
    · rfl
    exact W.reset (W.tale.previous hk (Nat.sub_le ..))
  have hb : u ≤ W.p (W.base k) := by
    unfold u; split
    · omega
    exact W.in_order (by omega)
  rw [← hh]
  apply fresh_idle _ (hb.trans (W.time.strict.monotone (Nat.le_add_right ..)))
  intro t hl ht
  by_contra he
  obtain ⟨x,hx⟩ := found _ he
  obtain ⟨i,rfl,rfl⟩ := W.time.locate hx
  rw [Function.comp_apply,hx,edit] at he
  obtain ⟨l,_,h₁,h₂⟩ := W.edits he
  rcases lt_trichotomy l k with h|rfl|h
  · have he := W.increasing.monotone (show l ≤ k-1 by omega)
    unfold u at hl
    rw [ite_eq_right (by omega)] at hl
    have := W.time.strict.monotone h₂
    unfold first at *; omega
  · exact ht.not_ge (W.time.strict.monotone h₁)
  have hh := W.before h
  have := W.time.strict.lt_iff_lt.mp ht
  unfold change write Plan.pos at *; omega

end Run

end Scroll

end Attainable
end
