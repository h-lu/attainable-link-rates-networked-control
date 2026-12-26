module

public import RateReview.Proofs.Line.Relation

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


theorem combine_rules (hr : Rules M P R τ β K) (ht : Rules M P T τ β K) :
    Rules M P (combine R T) τ β K := by
  have hs (j) : Rules M P (select R T j) τ β K := by unfold select; split <;> assumption
  refine ⟨fun w => (hs _).paid (Offerings.strip w),?_⟩
  intro k
  obtain ⟨ε,hε,hε',hr'⟩ := hr.strict k
  obtain ⟨δ,hδ,_,ht'⟩ := ht.strict k
  refine ⟨min ε δ,lt_min hε hδ,(min_le_left ..).trans hε',?_⟩
  intro w
  change (select R T w.1).accept (Offerings.strip w) →
    Offer.allowed τ ((select R T w.1).item (Offerings.strip w)) →
    done ((select R T w.1).item (Offerings.strip w)) = false → _ →
    Inside K (point ((select R T w.1).item (Offerings.strip w)).1.1) _
  unfold select
  split
  · intro ha ho hd hl
    obtain ⟨z,hz,he⟩ := hr' (Offerings.strip w) ha ho hd hl
    exact ⟨_,hz,fun i => (add_le_add le_rfl (min_le_left ..)).trans (he i)⟩
  intro ha ho hd hl
  obtain ⟨z,hz,he⟩ := ht' (Offerings.strip w) ha ho hd hl
  exact ⟨_,hz,fun i => (add_le_add le_rfl (min_le_right ..)).trans (he i)⟩

theorem Offers.left (T : Menu 4) (h : Offers M P R τ X v j x) :
    Offers M P (combine R T) τ X v (Nat.pair 0 j) x := by
  obtain ⟨e,ha,he,hs⟩ := h
  refine ⟨e,?_,?_,hs⟩
  · simpa only [Offerings.combine,Scroll.note,pick_left,Offerings.strip,Nat.unpair_pair]
  simpa only [Offerings.combine,Scroll.note,pick_left,Offerings.strip,Nat.unpair_pair]

structure Finished (M : Speed.Meter I A) (P : Speed.Meter J C) (R : Menu 4)
    (τ : Attainable.Row) (v : Vec 4) (j : ℕ) (x : ℕ → ℕ) (k : ℕ) : Prop where
  accept : R.accept (Scroll.note j x k)
  ok : Offer.allowed τ (R.item (Scroll.note j x k))
  done : Offer.done (R.item (Scroll.note j x k)) = true
  paid : ∀ n, Pay M P (R.item (Scroll.note j x k)) n
  limit : point (R.item (Scroll.note j x k)).1.1 ≤ v

theorem Finished.part (h : Finished M P (combine R T) τ v j x k) :
    Finished M P (select R T j) τ v j.unpair.2 x k :=
  ⟨h.accept,h.ok,h.done,h.paid,h.limit⟩

def Outcome (M : Speed.Meter I A) (P : Speed.Meter J C) (R : Menu 4)
    (τ : Attainable.Row) (X : Kind) (v : Vec 4) (j : ℕ) (x : ℕ → ℕ) :=
  (∃ k, Finished M P R τ v j x k) ∨
    ∃ B, ∃ f : Tape 4, ∃ S : Scene f, Infinite R τ X v j x B S

theorem Outcome.part (h : Outcome M P (combine R T) τ X v j x) :
    Outcome M P R τ X v j.unpair.2 x ∨ Outcome M P T τ X v j.unpair.2 x := by
  have hh : Outcome M P (select R T j) τ X v j.unpair.2 x := by
    rcases h with ⟨k,hk⟩|⟨B,f,S,hS⟩
    · exact .inl ⟨k,hk.part⟩
    exact .inr ⟨B,f,S,hS.part⟩
  unfold select at hh
  split at hh <;> tauto

theorem Outcome.universal_of (h : Outcome M P universal τ X v j x) :
    Admits j x ∧ X = .A ∧ split (price j x) ≤ v := by
  rcases h with ⟨k,hk⟩|⟨B,f,S,hS⟩
  · exact (Bool.false_ne_true hk.done).elim
  exact universal_limit hS

variable {D : R.Solver} {u : ℕ → Option (Scroll.Plan.Cmd D)} {w : ℕ → Scroll.Plan.Cmd D}

theorem outcome (hu : Witness M P D τ X v u B)
    (hr : Rules M P R τ β K) (ho : v ∉ interior K) (hi : v 0 < 1)
    (hw : Repeats u w) {W : Play R (Scroll.Plan.event D ∘ w)} (hp : Path M P τ X v B W) :
    Outcome M P R τ X v W.j W.a := by
  rcases hp.limits hi with ⟨k,hk,_,hl⟩|⟨he,hn⟩
  · exact .inl ⟨k,W.accepted hk,hp.valid k hk,hp.terminal space hr ho hk hl,hp.paid k hk,hl⟩
  exact .inr ⟨B,_,W.scene,he,fun _ => rfl,fun k => W.accepted (he k),
    fun k => hp.valid k (he k),fun k => (W.tale.prior (he (k+1)) (Nat.lt_succ_self k)).2,
    hp.cap,fun hX => hu.dominated space hr ho (hu.effective hX) hw W he,hu.modulus,hn⟩

theorem witness_outcome (hu : Witness M P D τ X v u B)
    (hr : Rules M P R τ β K) (ho : v ∉ interior K) (hi : v 0 < 1) :
    ∃ j x, Outcome M P R τ X v j x := by
  obtain ⟨w,hw,W,hp⟩ := hu.obtain_path space hr ho hi
  exact ⟨_,_,outcome hu hr ho hi hw hp⟩

end Line

end Attainable
end
