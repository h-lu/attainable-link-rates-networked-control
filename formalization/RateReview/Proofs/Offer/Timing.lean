module

public import RateReview.Proofs.Offer.Phase

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}

namespace Play

variable {R : Menu d} {b : Events d} (W : Play R b)

abbrev n₀ := idx (W.deal 0)
abbrev m₀ := code (W.deal 0)
abbrev start := offset (W.deal 0)

def times (i) := if i ≤ W.n₀+W.m₀ then W.prior 0 (W.start+i) else W.first 0

theorem upto {i} (hi : i ≤ W.n₀+W.m₀) :
    W.times i = W.prior 0 (W.start+i) := ite_eq_left hi

theorem at_end : W.times (W.n₀+W.m₀+1) = W.first 0 := ite_eq_right (by omega)

theorem times_lt {i} (hi : i ≤ W.n₀+W.m₀) : W.times i < W.first 0 := by
  rw [W.upto hi]
  exact W.prior_lt (inside _ hi)

theorem times_head {i} (hi : i ≤ W.n₀+W.m₀) (h₀ : W.E 0) (hen : R.en = true) :
    actions R b (W.times i) = op ((setup (W.deal 0))[W.start+i]'(inside _ hi)) := by
  rw [W.upto hi,W.prelude h₀ _ (inside _ hi) hen]

theorem time_gap {i} (hi : i ≤ W.n₀+W.m₀) :
    W.times i < W.times (i+1) ∧ W.times (i+1) ≤ W.first 0 := by
  rcases hi.eq_or_lt with rfl|h
  · rw [W.at_end]
    exact ⟨W.times_lt le_rfl,le_rfl⟩
  refine ⟨?_,(W.times_lt h).le⟩
  rw [W.upto hi,W.upto h]
  exact W.prior_strict _ (by omega)

theorem load_track (h₀ : W.E 0) (ha : arm (W.deal 0) = true) :
    Gauge.Track (actions R b) W.n₀ W.m₀ W.times := by
  have hgood := W.armed h₀ ha
  have hen := (W.proper h₀).2.1 hgood.1
  refine ⟨?_,?_,?_,fun i hi => (W.time_gap hi).1,?_,?_⟩
  · rw [W.times_head (Nat.zero_le _) h₀ hen]
    have hh := reset (W.deal 0)
    exact congrArg op hh
  · intro i hi
    rw [W.times_head (by omega) h₀ hen]
    exact congrArg op (supplyL _ hi)
  · intro i hi
    rw [W.times_head (by omega) h₀ hen]
    exact congrArg op (supplyR _ hi)
  · intro i hi t hl ht
    rw [actions,decideOp,hen,W.locked (ht.trans_le (W.time_gap hi).2)]
    suffices fire (b t) = .pause from this
    rcases fire_cases (b t) with hz|⟨z,hz⟩
    · exact hz
    obtain ⟨k,hk,r,hr,rfl,_⟩ := W.token hz
    have hle := (W.alone h₀ hgood.2.1 k).mp hk
    obtain rfl : k = 0 := by omega
    rw [W.upto hi] at hl
    have h₁ := (W.prior_strict 0).lt_iff_lt.mp hl
    change r < (setup (W.deal 0)).length at hr
    rw [length] at hr
    change r < W.start+(W.n₀+W.m₀+1) at hr
    have hi' : i+1 ≤ W.n₀+W.m₀ := by omega
    rw [W.upto hi'] at ht
    have := (W.prior_strict 0).lt_iff_lt.mp ht
    omega
  intro t ht
  rw [W.at_end] at ht
  exact W.scan_iff.mpr ⟨h₀,ha,ht⟩

end Play

end Offer

end Attainable
end
