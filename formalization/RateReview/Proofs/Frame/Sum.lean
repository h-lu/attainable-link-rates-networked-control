module

public import RateReview.Proofs.Frame.Credit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}

variable {c : Option A → ℝ} {v r δ : ℝ} {q : Tick C A}


def fee (c : Option A → ℝ) (z : ℕ → Tick C A) (t : ℕ) := c (z t).bill


theorem ledger (hc : UnitCost c) (hr : 0 ≤ r ∧ r ≤ 1) (hf : Funded C r)
    (hz : Valid z) (t n) :
    blockCost (fun i => due c r (z i)) t n + credit c r (z (t+n)) ≤
      credit c r (z t) + blockCost (fee c z) t n - n*paid C r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blockCost_add,blockCost_add (fee c z),blockCost_one,blockCost_one,
      ← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    unfold fee at *
    linarith [step_le hc hr hf (hz.step (t+n))]

theorem lower (hc : UnitCost c) (hr : 0 ≤ r ∧ r ≤ 1) (hf : Funded C r)
    (hz : Valid z) (t n) :
    blockCost (fun i => due c r (z i)) t n ≤
      ceiling C + blockCost (fee c z) t n - n*paid C r := by
  linarith [(limits hc hr (z t)).2,(limits hc hr (z (t+n))).1,ledger hc hr hf hz t n]

theorem variable_cost (h : Emits z u) (c : Option A → ℝ) (r : ℝ) (t n) :
    blockCost (fun i => due c r (z i)) t n =
      C.width * (blockCost (c ∘ u) (count z t) (count z (t+n)-count z t) -
        ↑(count z (t+n)-count z t : ℕ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blockCost_add,blockCost_one,← Nat.add_assoc,count,ih,due]
    split
    · next he =>
      have hh : count z t ≤ count z (t+n) := mono z (by omega)
      rw [show count z (t+n)+1-count z t=count z (t+n)-count z t+1 by omega,
        blockCost_add,blockCost_one,Nat.add_sub_of_le hh,Function.comp_apply,h _ he]
      push_cast; ring
    simp

theorem live (hc : UnitCost c) (hr : 0 ≤ r ∧ r ≤ 1) (hf : Funded C r)
    (hz : Valid z) {B : ℕ} (hlt : v < paid C r)
    (h : ∀ t n, blockCost (fee c z) t n ≤ n*v+B) : Live z := by
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    by_contra! he
    have hh (i) : due c r (z (t+i)) = 0 := by
      apply ite_eq_right
      intro hc'
      have := count_strict hc' (Nat.lt_succ_self (t+i))
      have := mono z (Nat.le_add_right t i)
      specialize he (t+i).succ
      omega
    obtain ⟨n,hn⟩ := exists_nat_gt (((ceiling C:ℝ)+B)/(paid C r-v))
    have hs : blockCost (fun i => due c r (z i)) t n = 0 := by simp [blockCost,hh]
    linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hn,lower hc hr hf hz t n,h t n]

theorem cap (hc : UnitCost c) (hr : 0 ≤ r ∧ r ≤ 1) (hf : Funded C r)
    (hz : Valid z) (hl : Live z) (he : Emits z u) {B : ℕ}
    (h : ∀ t n, blockCost (fee c z) t n ≤ n*paid C r+B) (t n) :
    blockCost (c ∘ u) t n ≤ n*r+↑(ceiling C+B : ℕ) := by
  obtain ⟨s,_,hs⟩ := at_count hl t
  obtain ⟨m,hm⟩ : ∃ m, count z (s+m) = t+n := by
    by_cases hn : n=0
    · exact ⟨0,by simpa [hn]⟩
    obtain ⟨j,hj,he'⟩ := at_count hl (t+n)
    have hsj : s ≤ j := by
      by_contra! hl'
      have := mono z hl'.le
      omega
    exact ⟨j-s,by rw [Nat.add_sub_of_le hsj,he']⟩
  have hh := lower hc hr hf hz s m
  rw [variable_cost he,hm,hs,Nat.add_sub_cancel_left] at hh
  have hu : (1:ℝ) ≤ C.width := by exact_mod_cast C.positive
  push_cast
  by_contra! hn
  have hp : 0 < blockCost (c ∘ u) t n - n*r := by
    linarith [Nat.cast_nonneg (α := ℝ) (ceiling C),Nat.cast_nonneg (α := ℝ) B]
  linarith [h s m,mul_le_mul_of_nonneg_right hu hp.le]

end Frame

end Attainable
end
