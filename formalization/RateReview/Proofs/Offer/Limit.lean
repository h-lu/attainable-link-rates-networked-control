module

public import RateReview.Proofs.Offer.Controller

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}


def Repeats {A : Type} (u : ℕ → Option A) (v : ℕ → A) :=
  ∀ N, ∃ k, Branch.Segment u k N v

theorem recurrent {A : Type} [Finite A] (F : ℕ → ℕ → A) :
    ∃ v : ℕ → A, ∀ N, ∃ᶠ m in atTop, ∀ t < N, F m t = v t := by
  let X k := {w : ℕ → A // ∃ᶠ m in atTop, ∀ t < k, F m t = w t}
  have hh (k) (w : X k) : ∃ a, ∃ᶠ m in atTop, (∀ t < k, F m t = w.val t) ∧ F m k = a := by
    apply frequently_exists.mp
    exact w.property.mono fun m h => ⟨_,h,rfl⟩
  choose a ha using hh
  let step (k) (w : X k) : X (k+1) :=
    ⟨Function.update w.val k (a k w),(ha k w).mono (by
      rintro m ⟨he,hk⟩ t ht
      rcases (Nat.le_of_lt_succ ht).eq_or_lt with rfl|h
      · simpa
      rw [Function.update_of_ne h.ne,he _ h])⟩
  let p : ∀ k, X k := Nat.rec (motive := X)
    ⟨F 0,Eventually.frequently (.of_forall fun _ _ ht => (Nat.not_lt_zero _ ht).elim)⟩ step
  let v k := a k (p k)
  have he (N) (t) (ht : t < N) : (p N).val t = v t := by
    induction N with
    | zero => omega
    | succ N ih =>
      change Function.update _ _ _ _ = _
      rcases (Nat.le_of_lt_succ ht).eq_or_lt with rfl|h
      · rw [Function.update_self]
      rw [Function.update_of_ne h.ne]; exact ih h
  exact ⟨v,fun N => (p N).property.mono fun m h t ht => (h _ ht).trans (he N t ht)⟩

theorem extract {A : Type} [Finite A] {u : ℕ → Option A}
    (h : ∀ N, ∃ k v, Branch.Segment u k N v) : ∃ v, Repeats u v := by
  choose k F hf using h
  obtain ⟨v,hv⟩ := recurrent F
  refine ⟨v,fun N => ?_⟩
  obtain ⟨m,hm,he⟩ := frequently_atTop.mp (hv N) N
  exact ⟨k m,(hf m).1,fun i hi => ((hf m).2 _ (hi.trans_le hm)).trans
    (congrArg some (he i hi))⟩

theorem Repeats.periodic {A : Type} {u : ℕ → Option A} {v : ℕ → A}
    (h : Repeats u v) (hp : PeriodicTail u) : PeriodicTail v := by
  obtain ⟨m,s,hs,he⟩ := hp
  refine ⟨m,s,hs,fun i hi => ?_⟩
  obtain ⟨k,hk⟩ := h (i+s+1)
  apply Option.some.inj
  rw [← hk.2 (i+s) (by omega),← hk.2 i (by omega),
    show k+(i+s+1) = k+(i+1)+s by omega,he _ (by omega)]


variable {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
  {τ : Attainable.Row} {δ : ℝ}

variable {R : Menu d} {D : R.Solver} {u : ℕ → Option (Plan.Cmd D)} {v : ℕ → Plan.Cmd D}

namespace Repeats

theorem plays (h : Repeats u v) (ho : Branch.Obeys (Plan.law D) u) :
    (Plan.law D).Plays v := by
  intro i
  obtain ⟨k,hk⟩ := h (i+1)
  exact ho.2 k (i+1) v hk i (by omega)

theorem checks (h : Repeats u v) (ho : Branch.Obeys (Plan.law D) u)
    (hp : (controller D M P).Pass 0 u δ) (N : ℕ) :
    Through M P (actions R (Plan.event D ∘ v)) δ N := by
  obtain ⟨k,hk⟩ := h N
  exact (segment_safe hk hp).congr (fun t _ => source v (h.plays ho) t)

theorem cost (h : Repeats u v) (ho : Branch.Obeys (Plan.law D) u)
    {B x} (hc : Cap (transmit D u) x B) :
    Cap (output (Plan.event D ∘ v)) x B := by
  intro m i a n
  obtain ⟨k,hk⟩ := h (a+n)
  rw [block_eq (g := charge (transmit D u) i) (b := k+(a+1)) (fun t ht => by
    rw [charge,charge,transmit,show k+(a+1)+t = k+(a+t+1) by omega,hk.2 _ (by omega),
      Option.bind_some,Plan.output (h.plays ho)]; rfl)]
  exact hc _ _ _ _

end Repeats

end Offer

end Attainable
end
