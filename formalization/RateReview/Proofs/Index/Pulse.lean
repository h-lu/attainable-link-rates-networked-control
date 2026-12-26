module

public import RateReview.Proofs.Index.Tests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}


def cleared (n a i l m : ℕ) :=
  ∀ j < l, ∃ t < m, Contest.done (failure n a i j) t

def pulse (n a i l m : ℕ) :=
  cleared n a i l m ∧ ∀ r < m, ¬ cleared n a i l r

def rise (n a k : ℕ) :=
  if pulse n a k.unpair.1 k.unpair.2.unpair.1 k.unpair.2.unpair.2 then k.unpair.1 else k

@[fun_prop] theorem pr_clear : PrimrecPred fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    cleared z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by unfold cleared; fun_prop

@[fun_prop] theorem pr_pulse : PrimrecPred fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    pulse z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by unfold pulse; fun_prop

@[fun_prop] theorem pr_rise : Primrec fun z : ℕ × ℕ × ℕ =>
    rise z.1 z.2.1 z.2.2 := by unfold rise; fun_prop

theorem below (n a k) : rise n a k ≤ k := by
  unfold rise
  split
  · exact (Nat.left_le_pair k.unpair.1 k.unpair.2).trans_eq (Nat.pair_unpair k)
  exact le_rfl

theorem bounded {P : ℕ → ℕ → Prop} (h : ∀ i < l, ∃ m, ∀ k ≥ m, P i k) :
    ∃ m, ∀ i < l, ∀ k ≥ m, P i k := by
  induction l with
  | zero => exact ⟨0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ l ih =>
    obtain ⟨b,hb⟩ := ih fun i hi => h i (by omega)
    obtain ⟨c,hc⟩ := h l (by omega)
    refine ⟨b+c,fun i hi k hk => ?_⟩
    rcases eq_or_ne i l with rfl|hl
    · exact hc _ (by omega)
    exact hb i (by omega) _ (by omega)

theorem appears (h : ∀ j, halts (failure n a i j)) (l) :
    ∃ k ≥ l, rise n a k = i := by
  have hp : ∃ m, cleared n a i l m := by
    have hh (j) (_ : j < l) : ∃ m, ∀ k ≥ m, ∃ t < k, Contest.done (failure n a i j) t := by
      obtain ⟨t,ht⟩ := (Contest.halts_iff _).mp (h j)
      exact ⟨t+1,fun k hk => ⟨t,hk,ht⟩⟩
    obtain ⟨m,hm⟩ := bounded hh
    exact ⟨m,fun j hj => hm j hj m le_rfl⟩
  have ht : pulse n a i l (Nat.find hp) := ⟨Nat.find_spec hp,fun _ => Nat.find_min hp⟩
  exact ⟨Nat.pair i (Nat.pair l (Nat.find hp)),
    (Nat.left_le_pair ..).trans (Nat.right_le_pair ..),by simp [rise,ht]⟩

theorem once (n a i l) : ∃ b, ∀ k ≥ b,
    ∀ m, pulse n a i l m → k ≠ Nat.pair i (Nat.pair l m) := by
  by_cases he : ∃ m, pulse n a i l m
  · obtain ⟨j,hj⟩ := he
    refine ⟨Nat.pair i (Nat.pair l j)+1,fun k hk m hm => ?_⟩
    have hh : m = j := le_antisymm (le_of_not_gt (fun h => hm.2 j h hj.1))
      (le_of_not_gt (fun h => hj.2 m h hm.1))
    rw [hh]; omega
  exact ⟨0,fun _ _ m h => (he ⟨m,h⟩).elim⟩

theorem vanishes (h : ∀ i, ∃ j, NeverHalts (failure n a i j)) (l) :
    ∃ b, ∀ k ≥ b, l ≤ rise n a k := by
  have ha (i : ℕ) (_ : i < l) : ∃ b, ∀ k ≥ b, ∀ s m, pulse n a i s m →
      k ≠ Nat.pair i (Nat.pair s m) := by
    obtain ⟨j,hj⟩ := h i
    obtain ⟨b,hb⟩ := bounded (l := j+1) (fun s _ => once n a i s)
    refine ⟨b,fun k hk s m hp => hb s ?_ k hk m hp⟩
    by_contra! hh
    obtain ⟨t,_,ht⟩ := hp.1 j hh
    exact (Contest.never_iff _).mp hj t ht
  obtain ⟨b,hb⟩ := bounded ha
  refine ⟨l+b,fun k hk => ?_⟩
  unfold rise
  split
  · next hp =>
    by_contra! hh
    apply hb _ hh k (by omega) _ _ hp
    rw [Nat.pair_unpair,Nat.pair_unpair]
  omega

end Index

end Attainable
end
