module

public import RateReview.Proofs.Scroll.Location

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

theorem active_strip (hk : W.E k) :
    active (edit update ∘ b) (W.first k) = R.strip (W.x k) := by
  have he : W.write k + (R.strip (W.x k)).reverse.length = W.change k := by
    rw [write,List.length_reverse,change,Plan.pos,Nat.add_assoc]
  have hh := install_one W.time update (l := (R.strip (W.x k)).reverse) (W.write k)
    (fun i hi => by rw [W.draw hk hi]; rfl)
    (by rw [he,W.flip hk]; rfl) (W.clean hk)
  rw [he,List.reverse_reverse] at hh
  exact hh

theorem blank (h : W.E 0 → t < W.first 0) : project update b t = none := by
  rw [Reel.line W.time update (Nat.zero_le t),show active (edit update ∘ b) 0 = [] from rfl,
    silent]
  intro i _ ht hi
  obtain ⟨k,hk,rfl⟩ := W.changed hi
  exact (h (W.tale.previous hk (Nat.zero_le _))).not_ge
    ((W.increasing.monotone (Nat.zero_le k)).trans ht)

theorem visible (hk : W.E k) (ht : W.first k ≤ t)
    (hh : W.E (k+1) → t < W.first (k+1)) :
    project update b t = front (R.strip (W.x k)) (t-W.first k) := by
  rw [Reel.line W.time update ht,W.active_strip hk]
  intro i hl hu hi
  obtain ⟨l,he,rfl⟩ := W.changed hi
  have hkl := W.strict.lt_iff_lt.mp (W.time.strict.lt_iff_lt.mp hl)
  exact (hh (W.tale.previous he hkl)).not_ge ((W.increasing.monotone hkl).trans hu)

theorem chose (hk : W.E k) : R.accept (W.x k) := W.tale.ok k hk

theorem track (t : ℕ) :
    (W.E 0 → t < W.first 0) ∨
    ∃ k, W.E k ∧ W.first k ≤ t ∧ (W.E (k+1) → t < W.first (k+1)) := by
  by_cases h : W.E 0 → t < W.first 0
  · exact .inl h
  push Not at h
  have hex : ∃ i, ¬ (W.E i ∧ W.first i ≤ t) :=
    ⟨t+1,fun he => (Nat.not_lt.mpr he.2) (W.increasing.id_le (t+1))⟩
  have hn := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero => rw [e] at hn; contradiction
  | succ k =>
    rw [e] at hn
    have hk := not_not.mp (Nat.find_min hex (show k < Nat.find hex by omega))
    exact .inr ⟨k,hk.1,hk.2,fun he => not_le.mp fun ht => hn ⟨he,ht⟩⟩

theorem installed (hk : W.E k) : b (W.first k-1) = .mark (press (Flip (R.arm (W.x k)))) := by
  rw [first,Nat.add_sub_cancel,W.time.atTime,W.flip hk]

theorem marker {z} (ht : b t = .mark (press (Flip z))) :
    ∃ k, W.E k ∧ t+1 = W.first k ∧ R.arm (W.x k) = z := by
  obtain ⟨i,rfl,hi⟩ := W.time.locate ht
  obtain ⟨k,hk,rfl,he⟩ := W.flip_at hi
  exact ⟨k,hk,rfl,he⟩

theorem prepared (hk : W.E k) (hi : i < (R.prelude (W.x k)).length) :
    b (W.prior k i) = .mark (press (Start (R.prelude (W.x k))[i])) := by
  rw [prior,W.time.atTime,W.head hk hi]

theorem token {z} (ht : b t = .mark (press (Start z))) :
    ∃ k, W.E k ∧ ∃ i, ∃ hi : i < (R.prelude (W.x k)).length,
      t = W.prior k i ∧ (R.prelude (W.x k))[i] = z := by
  obtain ⟨l,rfl,hl⟩ := W.time.locate ht
  obtain ⟨k,hk,i,hi,rfl,he⟩ := W.start_at hl
  exact ⟨k,hk,i,hi,rfl,he⟩

theorem prior_strict (k) : StrictMono (W.prior k) :=
  fun _ _ h => W.time.strict (Nat.add_lt_add_left h _)

theorem prior_lt (hi : i < (R.prelude (W.x k)).length) :
    W.prior k i < W.first k := by
  unfold prior first
  apply Nat.lt_succ_of_le
  apply W.time.strict.monotone
  rw [change,Plan.pos]; omega

theorem first_pos (k) : 0 < W.first k := Nat.succ_pos _

theorem last_iff (hk : W.E k) (hl : R.last (W.x k) = true) :
    ∀ i, W.E i ↔ i ≤ k := by
  intro i
  refine ⟨fun hi => ?_,W.tale.previous hk⟩
  by_contra! h
  have hh : R.last (W.x k) = false := (W.tale.prior hi h).2
  exact Bool.false_ne_true (hh.symm.trans hl)

theorem end_stops (hk : W.E k) (hl : R.last (W.x k) = true) : R.book.game.Stops W.f := by
  refine ⟨W.c (k+1),?_⟩
  rw [W.tale.stopped k hk hl _ le_rfl]
  simp [Book.game]

end Run

end Scroll

end Attainable
end
