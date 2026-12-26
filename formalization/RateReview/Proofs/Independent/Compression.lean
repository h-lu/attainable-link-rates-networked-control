module

public import RateReview.Proofs.Independent.Splice

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Independent
open Effective Automata Schedule

variable {p : Plant} {s : Protocol p} {e : Edge p} {v : Vertex p} {t n : ℕ}
variable {r R : ℝ} {c : State p → ℕ} {w x : ℕ → State p} {u y : Reports p}

theorem simulation (hp : IndependentPlant p) (hs : SafeAt p s R) (hr : r ≤ R)
    (hc : Fine p (R-r) c) (hx : x 0 ∈ target p)
    (ha : ∀ i < n+1, Advance s c R r x y i) :
    AtDepth p (x (n+1)) ∧ Merged s c R r x y (n+1) := by
  have h₀ := ha 0 (by omega)
  have hraw : Raw s c R r x y n := by
    induction n with
    | zero =>
      intro e
      have ht := (initial_depth hp hs hr hx h₀).mem hp.1
      refine ⟨x,y,rfl,rfl,ht,rfl,rfl,?_⟩
      intro i hi hi'
      omega
    | succ n ih =>
      have hprev : ∀ i < n+1, Advance s c R r x y i := fun _ hi => ha _ (by omega)
      have h := ih hprev
      have ht := (h.depth hp hs hr hc hx hprev).mem hp.1
      exact (h.merge hp.1 hc h₀ (ha _ (by omega)) ht).extend hp hs.1 (by omega) (ha _ (by omega))
  have hd := hraw.depth hp hs hr hc hx ha
  exact ⟨hd,hraw.merge hp.1 hc h₀ (ha _ (by omega)) (hd.mem hp.1)⟩

theorem compression : Schedule.Compression := by
  rintro p hp s ⟨R,hR,hs⟩
  obtain ⟨r,hr,hr'⟩ := exists_between (show 1 < R from hR)
  obtain ⟨c,hc⟩ := fine_exists hp.1 (sub_pos.mpr hr')
  let := hc.1.fintype
  refine ⟨compressed s (profile s c R r),⟨r,hr,legal_compressed s _ hs.1,?_⟩,
    bounded_compressed _ _,rfl⟩
  intro n x y hx ha t ht
  exact (simulation hp hs hr'.le hc hx (y := y) (n := t)
    (fun _ hi => ha _ (hi.trans_le ht))).1

end Independent

theorem flow_enumeration : FlowEnumeration := (Schedule.enumeration Independent.compression).flow

theorem rational_agreement : RationalAgreement := (Schedule.enumeration Independent.compression).agreement

end Attainable
end
