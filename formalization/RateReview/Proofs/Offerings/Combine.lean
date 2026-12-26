module

public import RateReview.Proofs.Offerings.Play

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

def select (R T : Menu d) (j : ℕ) := if j.unpair.1 = 0 then R else T
def strip (w : Page) : Page := (w.1.unpair.2,w.2)

@[fun_prop] theorem pr_strip : Primrec strip := by unfold strip; fun_prop

def combine (R T : Menu d) : Menu d where
  en := R.en || T.en
  accept w := (select R T w.1).accept (strip w)
  item w := (select R T w.1).item (strip w)
  ca := by
    have hh : ComputablePred fun w : Page => w.1.unpair.1 = 0 := by fun_prop
    exact (disjunction (conjunction hh (Effective.preimage R.ca pr_strip.to_comp))
      (conjunction hh.not (Effective.preimage T.ca pr_strip.to_comp))).of_eq fun w => by
        unfold select; split <;> simp_all
  ci := (c_ite (by fun_prop : ComputablePred fun w : Page => w.1.unpair.1 = 0)
      (R.ci.comp pr_strip.to_comp) (T.ci.comp pr_strip.to_comp)).of_eq fun w => by
    unfold select; split <;> rfl
  good w h := by
    have hh := (select R T w.1).good (strip w) h
    refine ⟨hh.1,fun hn => ?_,hh.2.2⟩
    have he := hh.2.1 hn
    unfold select at he
    split at he <;> simp [he]

theorem pick_left (R T : Menu d) (j) : select R T (Nat.pair 0 j) = R := by
  simp [select,Nat.unpair_pair]

theorem pick_right (R T : Menu d) (j) : select R T (Nat.pair 1 j) = T := by
  simp [select,Nat.unpair_pair]

theorem Presents.enlarge {V : Menu d} (h : Presents M P V τ X x)
    (w : ℕ) (hw : ∀ j, select R T (Nat.pair w j) = V) :
    Presents M P (combine R T) τ X x := by
  obtain ⟨j,a,e,ha,he,hs⟩ := h
  refine ⟨Nat.pair w j,a,e,?_,?_,hs⟩
  · simpa only [combine,note,hw,strip,Nat.unpair_pair]
  simpa only [combine,note,hw,strip,Nat.unpair_pair]

theorem Presents.left (T : Menu d) (h : Presents M P R τ X x) :
    Presents M P (combine R T) τ X x := h.enlarge 0 (pick_left R T)

theorem Presents.right (R : Menu d) (h : Presents M P T τ X x) :
    Presents M P (combine R T) τ X x := h.enlarge 1 (pick_right R T)

theorem Infinite.part {S : Scene f} (h : Infinite (combine R T) τ X x j a B S) :
    Infinite (select R T j) τ X x j.unpair.2 a B S :=
  ⟨h.installed,h.band,h.accept,h.ok,h.next,h.rates,h.dominated,h.modulus,h.unending⟩

theorem Sound.combine_of (hr : Sound M P R τ h β s D) (ht : Sound M P T τ h β s D) :
    Sound M P (combine R T) τ h β s D := by
  have hs : ∀ j, Sound M P (select R T j) τ h β s D := by
    intro j; unfold select; split <;> assumption
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact fun w => (hs w.1).rules.paid (strip w)
  · intro k
    obtain ⟨ε,hε,hε',hr'⟩ := hr.rules.strict k
    obtain ⟨δ,hδ,_,ht'⟩ := ht.rules.strict k
    refine ⟨min ε δ,lt_min hε hδ,(min_le_left ..).trans hε',?_⟩
    intro w
    change (select R T w.1).accept (strip w) → allowed τ ((select R T w.1).item (strip w)) →
      done ((select R T w.1).item (strip w)) = false → _ →
      Inside (extend β D.K) (point ((select R T w.1).item (strip w)).1.1) _
    unfold select
    split
    · intro ha ho hd hl
      obtain ⟨z,hz,he⟩ := hr' (strip w) ha ho hd hl
      exact ⟨_,hz,fun i => (add_le_add le_rfl (min_le_left ..)).trans (he i)⟩
    intro ha ho hd hl
    obtain ⟨z,hz,he⟩ := ht' (strip w) ha ho hd hl
    exact ⟨_,hz,fun i => (add_le_add le_rfl (min_le_right ..)).trans (he i)⟩
  · exact fun X hi x hx w => (hs w.1).terminal X hi x hx (strip w)
  exact fun X hi x hx hu j a B _ S h' => (hs j).stream X hi x hx hu _ a B S h'.part

end Offerings

end Attainable
end
