module

public import RateReview.Proofs.Scroll.Tale

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Scroll
open Effective Grid Relay Reel Script

variable {A : Type} [Primcodable A]

namespace Book

variable {B : Book A} {j i k m : ℕ} {f : ℕ → Button A} {a c : ℕ → ℕ}
variable {E : ℕ → Prop}

namespace Tale
variable (h : B.Tale j f a c E)
include h

theorem strict : StrictMono c := by
  apply strictMono_nat_of_lt_succ
  intro i; rw [h.next,opening]; omega

theorem previous (hk : E k) (hi : i ≤ k) : E i := by
  induction k,hi using Nat.le_induction with
  | base => exact hk
  | succ k _ ih => exact ih (h.initial _ hk).1

theorem prior (hk : E k) (hi : i < k) : E i ∧ B.last (note j a i) = false :=
  h.initial i (h.previous hk hi)

theorem cases :
    (¬ E 0 ∧ ∀ t, f t = more) ∨
    (∃ k, E k ∧ ¬ E (k+1) ∧ ∀ t, c (k+1) ≤ t → f t = stop ∨ f t = more) ∨
    ∀ k, E k := by
  by_cases h' : ∀ k, E k
  · exact .inr (.inr h')
  push Not at h'
  have hn := Nat.find_spec h'
  have he (i) (hi : i < Nat.find h') := not_not.mp (Nat.find_min h' hi)
  cases hx : Nat.find h' with
  | zero =>
    rw [hx] at hn
    exact .inl ⟨hn,fun t => h.stalled 0 (.inl rfl) hn t (by rw [h.zero]; omega)⟩
  | succ k =>
    rw [hx] at hn
    have hk := he k (by omega)
    refine .inr (.inl ⟨k,hk,hn,fun t ht => ?_⟩)
    cases hb : B.last (note j a k) with
    | false => exact .inr (h.stalled _ (.inr ⟨k,rfl,hk,hb⟩) hn t ht)
    | true => exact .inl (h.stopped k hk hb t ht)

theorem interval (t) : ∃ k, c k ≤ t ∧ t < c (k+1) := by
  have hex : ∃ i, t < c i := ⟨t+1,h.strict.id_le (t+1)⟩
  have hi := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero => rw [e,h.zero] at hi; omega
  | succ k =>
    rw [e] at hi
    exact ⟨k,le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega)),hi⟩

theorem content (hk : E k) (ht : c k ≤ i) (ht' : i < c (k+1)) :
    f i = more ∨ f i = send ∨
      ∃ r, ∃ hr : r < (B.word (note j a k)).length,
        i = opening c a k+r ∧ f i = press (B.word (note j a k))[r] := by
  rcases lt_trichotomy i (c k+a k) with hl|rfl|hl
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact .inl (h.choosing k hk _ (by omega))
  · exact .inr (.inl (h.sent k hk))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show opening c a k ≤ i from hl)
  rw [h.next] at ht'
  exact .inr (.inr ⟨r,by omega,rfl,h.printed k hk r (by omega)⟩)

theorem locate {x : A} (he : f i = press x) :
    ∃ k, E k ∧ ∃ r, ∃ hr : r < (B.word (note j a k)).length,
      i = opening c a k+r ∧ (B.word (note j a k))[r] = x := by
  obtain ⟨k,hk,hk'⟩ := h.interval i
  have hv : E k := by
    rcases h.cases with ⟨_,h'⟩|⟨l,hl,_,h'⟩|h'
    · rw [h' i] at he; contradiction
    · rcases le_or_gt k l with hkl|hkl
      · exact h.previous hl hkl
      rcases h' i ((h.strict.monotone hkl).trans hk) with H|H <;> simp [H,press,stop,more] at he
    exact h' k
  rcases h.content hv hk hk' with h|h|⟨r,hr,hi,hx⟩
  · simp [h,press,more] at he
  · simp [h,press,send] at he
  rw [hx] at he
  exact ⟨k,hv,r,hr,hi,by simpa [press] using he⟩

theorem no_stop (hh : ∀ k, E k) : ¬ B.game.Stops f := by
  rintro ⟨t,ht⟩
  have hs : f t = stop := of_decide_eq_true ht
  obtain ⟨k,hk,hk'⟩ := h.interval t
  rcases h.content (hh k) hk hk' with h|h|⟨_,_,_,h⟩ <;> simp [h,press,more,send,stop] at hs

theorem sorted {r} (hr : r < (B.word (note j a k)).length) (hi : k < i) :
    opening c a k + r < opening c a i := by
  have h₀ := h.strict.monotone hi
  rw [h.next] at h₀
  unfold opening at *
  omega

end Tale
end Book

end Scroll

end Attainable
end
