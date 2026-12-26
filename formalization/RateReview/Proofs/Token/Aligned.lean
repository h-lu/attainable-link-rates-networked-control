module

public import RateReview.Proofs.Token.Language

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

def Solid (w : Trace) := ∀ i, w i ≠ none

theorem follows (hw : good T w) (hs : Solid w)
    (h : ∃ d, w t = some (d,finish)) : ∃ d, w (t+1) = some (d,birth) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨⟨y,b⟩,he⟩ := Option.ne_none_iff_exists'.mp (hs (t+1))
  have hh := hw.1 t
  rw [h,he,next,ite_eq_left rfl] at hh
  exact ⟨y,by rw [he,show b=birth from hh]⟩

theorem same (hw : good T w) (hs : Solid w)
    (ha : ¬∃ d, w t = some (d,finish)) :
    sign (w (t+1)) = sign (w t) ∧ ∀ e, w (t+1) ≠ some (e,birth) := by
  obtain ⟨⟨x,c⟩,hx⟩ := Option.ne_none_iff_exists'.mp (hs t)
  obtain ⟨⟨y,b⟩,hy⟩ := Option.ne_none_iff_exists'.mp (hs (t+1))
  have hh := hw.1 t
  have hc : c ≠ finish := by rintro rfl; exact ha ⟨x,hx⟩
  rw [hx,hy,next,ite_eq_right hc] at hh
  rw [hx,hy]
  exact ⟨hh.2,fun _ h => hh.1 (Prod.mk.inj (Option.some.inj h)).2⟩

def Changes (w : Trace) := ∀ a, ∃ j, sign (w (a+j)) ≠ sign (w a)

theorem reaches (hw : good T w) (hs : Solid w) (hc : Changes w) (a) :
    ∃ i, ∃ d, w (a+i) = some (d,finish) := by
  by_contra hn
  obtain ⟨j,hj⟩ := hc a
  apply hj
  clear hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,(same hw hs (fun h => hn ⟨j,h⟩)).1,ih]

theorem complete (hw : good T w) (hs : Solid w) (hc : Changes w) (he : Exact n w)
    (ha : w a = some (e,birth)) : Block w a n e := by
  have hm := reaches hw hs hc (a+1)
  let r := Nat.find hm
  have ht (i) (hi : i ≤ r) : sign (w (a+i)) = e ∧ ¬∃ d, w (a+i) = some (d,finish) := by
    induction i with
    | zero => simp [ha,sign,birth,finish]
    | succ i ih =>
      have hh := (same hw hs (ih (by omega)).2).1
      rw [← Nat.add_assoc]
      refine ⟨hh.trans (ih (by omega)).1,?_⟩
      rw [show a+i+1=a+1+i by omega]
      exact Nat.find_min hm hi
  have hw' (i) (hi : i ≤ r) : sign (w (a+i+1)) = e ∧ ∀ d, w (a+i+1) ≠ some (d,birth) :=
    (same hw hs (ht _ hi).2).imp_left fun h => h.trans (ht _ hi).1
  have h : Block w a r e := by
    refine ⟨ha,fun i hi => ?_,?_⟩
    · obtain ⟨⟨b,y⟩,hb⟩ := Option.ne_none_iff_exists'.mp (hs (a+i+1))
      have hb' := (hw' _ hi.le).1
      rw [hb] at hb'
      change b=e at hb'; subst b
      rcases y with _|(_|_)
      · exact hb
      · exact ((hw' _ hi.le).2 _ hb).elim
      exact ((ht _ hi).2 ⟨_,hb⟩).elim
    obtain ⟨d,hd⟩ := Nat.find_spec hm
    change w (a+1+r) = _ at hd
    rw [show a+1+r=a+r+1 by omega] at hd
    have hy := (hw' _ le_rfl).1
    rw [hd] at hy
    rw [hd,show d=e from hy]
  exact he _ _ _ h ▸ h

theorem series (hw : good T w) (hs : Solid w) (hc : Changes w) (he : Exact n w) :
    ∃ a, (∀ i, Block w (a+(n+2)*i) n (scan w a n i)) ∧
      ∀ k, Ternary.passes T n (initial (scan w a n) k) := by
  obtain ⟨j,hj⟩ := reaches hw hs hc 0
  obtain ⟨d,hd⟩ := follows hw hs hj
  let a := 0+j+1
  have hb (i) : Block w (a+(n+2)*i) n (scan w a n i) := by
    apply complete hw hs hc he
    suffices ∃ e, w (a+(n+2)*i) = some (e,birth) by
      obtain ⟨e,h⟩ := this; rw [scan,h]; rfl
    induction i with
    | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact ⟨d,hd⟩
    | succ i ih =>
      obtain ⟨e,h⟩ := ih
      have hl := (complete hw hs hc he h).last
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc _ n 2]
      exact follows hw hs ⟨e,hl⟩
  exact ⟨a,hb,fun k => hw.2 _ _ _ d (complete hw hs hc he hd) (fun _ _ => hs _)⟩

end Token

end Attainable
end
