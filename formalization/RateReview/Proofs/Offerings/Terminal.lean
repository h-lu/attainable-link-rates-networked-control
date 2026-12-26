module

public import RateReview.Proofs.Offerings.Names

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

def final (en : Bool) (q : RatVec d) (active : Bool) (w : Debt) : Deal d :=
  (steady q,en,true,active,w)

structure Terminal (d : ℕ) (en : Bool) where
  ok : ℕ → Prop
  bid : ℕ → RatVec d
  active : Bool
  debt : ℕ → Debt
  ca : ComputablePred ok
  cb : Computable bid
  cd : Computable debt
  enabled : active = true → en = true
  unit : ∀ j, ok j → Rhythm.unit (bid j)

namespace Terminal
variable (F : Terminal d en)

def item (j) := final en (F.bid j) F.active (F.debt j)

def menu : Menu d where
  en := en
  accept w := F.ok w.1 ∧ w.2.length = 1
  item w := F.item w.1
  ca := conjunction (Effective.preimage F.ca .fst) (by fun_prop)
  ci := by
    have hh : Primrec (fun z : RatVec d × Debt => final en z.1 F.active z.2) := by
      unfold final steady; fun_prop
    have hv := hh.to_comp.comp ((F.cb.pair F.cd).comp (Computable.fst (β := List ℕ)))
    exact hv.of_eq (fun _ => rfl)
  good w hw := by
    have hu := F.unit _ hw.1
    exact ⟨⟨hu,hu,le_rfl⟩,id,fun h => ⟨F.enabled h,rfl,hw.2⟩⟩

theorem uniform : Uniform en F.menu := ⟨rfl,fun _ => rfl⟩

theorem sound (H : Data h β s D)
    (hp : ∀ j, F.ok j → Covers M P β (extend β D.K) (F.item j))
    (hr : ∀ X, Included s X → ∀ x ∈ box d h, ∀ j, F.ok j →
      (∀ t, Pay M P (F.item j) t) → point (F.bid j) ≤ x → x ∈ D.U X) :
    Sound M P F.menu .base h β s D := by
  refine ⟨⟨fun _ hw _ => hp _ hw.1,fun _ => ⟨1-(β:ℝ),sub_pos.mpr H.small,le_rfl,
    fun _ _ _ h => (Bool.false_ne_true (Eq.symm h)).elim⟩⟩,
    fun X hi x hx _ hw _ _ => hr X hi x hx _ hw.1,?_⟩
  exact fun _ _ _ _ _ _ _ _ _ _ h => (Bool.false_ne_true (h.next 0).symm).elim

theorem presents (M : Meter I A) (P : Meter J C) (X : Kind) (hx : 0 ≤ x)
    (hj : F.ok j) (hh : ∀ t, Pay M P (F.item j) t) (hl : point (F.bid j) ≤ x) :
    Presents M P F.menu .base X x :=
  Presents.finish M P X hx (j := j) rfl ⟨hj,by simp [note]⟩ (fun _ => rfl) hh rfl hl

def plain (en : Bool) (L : Listing (RatVec d)) (hL : ∀ j, L.ok j → Rhythm.unit (L.item j)) :
    Terminal d en :=
  ⟨L.ok,L.item,false,fun _ => (0,0,0),L.po.computablePred,L.pi.to_comp,.const _,by simp,hL⟩

end Terminal

theorem cover_of_member {w : Deal d} (H : Data h β s D) (hw : point w.1.1 ∈ D.K) :
    Covers M P β (extend β D.K) w :=
  Inside.cover ⟨_,in_extend hw,fun _ => (add_zero _).le⟩ le_rfl H.small

end Offerings

end Attainable
end
