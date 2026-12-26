module

public import RateReview.Proofs.Line.Input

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


open Scroll

def price (j : ℕ) (x : ℕ → ℕ) := coord (side j) (letters x)

theorem installed (j x k) : series.band (note j x k) =
    steady (rates (side j) (initial (letters x) (k+1))) := by
  simp only [series,note,map_initial]; rfl

theorem small (j x) : price j x ∈ segment := segment_coord ..

theorem upper_rate (S : Scene f) (he : ∀ k, S.E k)
    (hb : ∀ k, S.band k = series.band (note j x k)) :
    Achieves .A f (split (price j x)) := by
  apply S.rates (L := fun m => m) (b := fun _ => 0) (nonneg (small j x)) he _ (by simp)
  intro m k hk _ i
  rw [hb,installed]
  exact ⟨(sandwich _ _ _ _).2.trans (add_le_add le_rfl (Slow.tol_down (by omega))),.inr le_rfl⟩

theorem lower_rate (S : Scene f) (he : ∀ k, S.E k)
    (hb : ∀ k, S.band k = series.band (note j x k)) (hw : Cap f v B) :
    split (price j x) ≤ v := by
  intro i
  by_contra! h
  obtain ⟨m,hm⟩ := tolerance_small (sub_pos.mpr h)
  let k := B m * 2^m
  have hl := S.floor hw (he k) i m (Nat.le_succ k)
  rw [hb,installed] at hl
  have h' := (sandwich (side j) (letters x) (k+1) i).1.trans hl
  unfold price at *
  linarith [tolerance_pos (k+1+5)]

def universal : Menu 4 := series.menu false

theorem universal_rules : Rules M P universal τ β K := by
  have hh (w : Page) :
      Inside K (point (universal.item w).1.1) (tolerance (w.2.length+5)) := by
    have h := funded (side w.1) (w.2.map value)
    rw [List.length_map] at h
    exact h
  refine ⟨fun w _ _ => (hh w).cover (tolerance_pos _).le space.room,?_⟩
  intro k
  refine ⟨min (tolerance (k+5)) (1-(β:ℝ)),lt_min (tolerance_pos _) (sub_pos.mpr space.room),
    min_le_right ..,fun w _ _ _ hl => ?_⟩
  obtain ⟨z,hz,he⟩ := hh w
  exact ⟨z,hz,fun i => (add_le_add le_rfl ((min_le_left ..).trans
    (Slow.tol_down (Nat.add_le_add_right hl 5)))).trans (he i)⟩

def Offers (M : Speed.Meter I A) (P : Speed.Meter J C) (R : Menu 4)
    (τ : Attainable.Row) (X : Kind) (v : Vec 4) (j : ℕ) (x : ℕ → ℕ) :=
  ∃ e, (∀ k, live e k → R.accept (note j x k)) ∧
    (∀ k, R.item (note j x k) = e k) ∧ Show M P τ X v x e

theorem Offers.presents (h : Offers M P R τ X v j x) : Presents M P R τ X v := ⟨_,_,h⟩

theorem universal_offer (M : Speed.Meter I A) (P : Speed.Meter J C) (τ)
    (h : Admits j x) : Offers M P universal τ .A (split (price j x)) j x := by
  let e k := universal.item (note j x k)
  refine ⟨e,fun k _ => h k,fun _ => rfl,fun _ _ h' => (Bool.false_ne_true h').elim,
      fun _ _ _ h' => (Bool.false_ne_true h').elim,by simp,by simp,?_⟩
  intro f S hE hb _
  exact upper_rate S (by rw [hE]; exact fun _ _ _ => rfl) hb

theorem universal_limit {S : Scene f} (h : Infinite universal τ X v j x B S) :
    Admits j x ∧ X = .A ∧ split (price j x) ≤ v := by
  refine ⟨h.accept,?_,lower_rate S h.installed h.band h.rates⟩
  have hm := immune (j := j) (x := x) h.accept
  have hn := h.dominated
  have hh := h.unending
  cases X <;> simp_all

end Line

end Attainable
end
