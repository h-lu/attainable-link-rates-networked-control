module

public import RateReview.Proofs.Offer.Menu

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}


def fire : Event (Action d) → Op
  | .mark (some (some (some (.inl (some z))))) => op z
  | _ => .pause

def decideOp (en : Bool) (e : Event (Action d)) (s : Bool) :=
  if en then (if s then Op.scan else fire e) else Op.off

def actions (R : Menu d) (b : Events d) (t : ℕ) := decideOp R.en (b t) (Plan.armed b t)

theorem fire_cases (e : Event (Action d)) :
    fire e = .pause ∨ ∃ z, e = .mark (press (Start z)) := by
  unfold fire
  split
  · exact .inr ⟨_,rfl⟩
  exact .inl rfl

theorem not_scan (e : Event (Action d)) : fire e ≠ .scan := by
  rcases fire_cases e with h|⟨⟨a,b⟩,rfl⟩
  · rw [h]; simp
  cases a <;> cases b <;> simp [fire,op]

namespace Play

variable {R : Menu d} {b : Events d} (W : Play R b)

theorem latch (h : Plan.armed b t = true) :
    W.E 0 ∧ arm (W.deal 0) = true ∧ W.first 0 ≤ t := by
  obtain ⟨i,hi,he⟩ := (Plan.armed_iff _).mp h
  obtain ⟨k,hk,hh,hz⟩ := W.marker he
  obtain rfl := (W.armed hk hz).2.2
  exact ⟨hk,hz,hh ▸ hi⟩

theorem locked (ht : t < W.first 0) : Plan.armed b t = false := by
  exact Bool.eq_false_iff.mpr fun h => ht.not_ge (W.latch h).2.2

theorem scan_iff : actions R b t = .scan ↔ W.E 0 ∧ arm (W.deal 0) = true ∧ W.first 0 ≤ t := by
  constructor
  · intro h
    unfold actions decideOp at h
    split at h
    · split at h
      · exact W.latch (by assumption)
      exact False.elim (not_scan _ h)
    contradiction
  rintro ⟨hk,hz,ht⟩
  have hh := (W.proper hk).2.1 (W.armed hk hz).1
  have he : b (W.first 0-1) = .mark (press (Flip true)) := by
    have h := W.installed hk
    rw [show R.plan.arm (W.x 0) = true from hz] at h
    exact h
  have hs := (Plan.armed_iff (b := b) t).mpr ⟨_,by have := W.first_pos 0; omega,he⟩
  simp [actions,decideOp,hh,hs]

theorem prelude (hk : W.E k) (i) (hi : i < (setup (W.deal k)).length)
    (hen : R.en = true) :
    actions R b (W.prior k i) = op (setup (W.deal k))[i] := by
  have hh : Plan.armed b (W.prior k i) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨h₀,hz,ht⟩ := W.latch he
    have hle := (W.alone h₀ (W.armed h₀ hz).2.1 k).mp hk
    obtain rfl : k = 0 := by omega
    exact (W.prior_lt hi).not_ge ht
  rw [actions,decideOp,hen,hh,W.prepared hk hi]
  rfl

theorem wall_at (hk : W.E k) (hn : nom (W.deal k) = true) :
    actions R b (W.prior k 0) = .seal := by
  rw [W.prelude hk 0 (zero_lt _) ((W.proper hk).2.1 hn)]
  exact (seal_iff _ _).mpr ⟨rfl,hn⟩

theorem wall_only (h : actions R b t = .seal) :
    ∃ k, W.E k ∧ nom (W.deal k) = true := by
  unfold actions decideOp at h
  split at h
  · split at h
    · contradiction
    rcases fire_cases (b t) with h'|⟨z,hz⟩
    · rw [h'] at h; contradiction
    obtain ⟨k,hk,i,hi,_,rfl⟩ := W.token hz
    rw [hz] at h
    exact ⟨k,hk,((seal_iff (W.deal k) hi).mp h).2⟩
  contradiction

end Play

end Offer

end Attainable
end
