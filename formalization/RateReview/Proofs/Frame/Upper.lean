module

public import RateReview.Proofs.Frame.Sum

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



theorem row_step (hc : UnitCost c) (f : ℕ → A) (ht : C.boot ≤ t) (r) :
    credit c r (stream C f (t+1)) = credit c r (stream C f t) +
      fee c (stream C f) t - paid C r - due c r (stream C f t) := by
  unfold fee
  have hv := (valid C f).step t
  rw [split ht] at *
  generalize rank C t = n at *
  generalize pos C t = j at *
  rw [block C f _ _] at *
  rw [row_due hc]
  cases he : stream C f (base C n+j.val+1) with
  | wait i =>
    rw [stream,dite_eq_right (by unfold base; omega)] at he
    contradiction
  | row i a x =>
    rw [he,Follows] at hv
    rw [credit]
    rcases hv with h|h
    · rw [ite_eq_left h.1,h.2.1,subtotal_zero,subtotal_zero]
    rw [ite_eq_right (by omega : j.val+1 ≠ C.span),h.1,h.2.2]

theorem balance (hc : UnitCost c) (f : ℕ → A) (ht : C.boot ≤ t) (r n) :
    blockCost (fun i => due c r (stream C f i)) t n + credit c r (stream C f (t+n)) =
      credit c r (stream C f t) + blockCost (fee c (stream C f)) t n - n*paid C r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blockCost_add,blockCost_add (fee c (stream C f)),blockCost_one,blockCost_one,
      ← Nat.add_assoc,Nat.cast_add,Nat.cast_one,row_step hc _ (by omega)]
    linarith

theorem upper (hc : UnitCost c) (f : ℕ → A) (C : Clock) (hr : 0 ≤ r)
    {B : ℕ} (hh : ∀ t n, blockCost (c ∘ launch f) t n ≤ n*r+B) (t n) :
    blockCost (fee c (stream C f)) t n ≤ n*paid C r+↑(ceiling C+C.width*B+C.boot : ℕ) := by
  have hb (t n) : blockCost (fee c (stream C f)) t n ≤ n := by
    simpa only [mul_one] using blockCost_le (c := fee c (stream C f))
      (M := 1) (fun i => (hc.bounds _).2) t n
  have hp : 0 ≤ paid C r := by unfold paid; positivity
  have he : (0:ℝ) ≤ (ceiling C : ℝ)+C.width*B := by positivity
  push_cast
  by_cases hu : 1 ≤ r
  · have hh' : 1 ≤ paid C r := (paid_one C).symm.le.trans (paid_mono C hu)
    linarith [hb t n,Nat.cast_nonneg (α := ℝ) C.boot,
      le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) hh']
  have hv : 0 ≤ r ∧ r ≤ 1 := ⟨hr,(not_le.mp hu).le⟩
  have ha (s m : ℕ) (hs : C.boot ≤ s) :
      blockCost (fee c (stream C f)) s m ≤ m*paid C r+((ceiling C:ℝ)+C.width*B) := by
    have h := balance hc f hs r m
    rw [variable_cost (emit C f)] at h
    have hd := hh (count (stream C f) s) (count (stream C f) (s+m)-count (stream C f) s)
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) C.width),
      (limits hc hv (stream C f s)).1,(limits hc hv (stream C f (s+m))).2]
  rcases le_or_gt C.boot t with ht|ht
  · linarith [ha t n ht,Nat.cast_nonneg (α := ℝ) C.boot]
  rcases le_or_gt n (C.boot-t) with hn|hn
  · have hn' : (n:ℝ) ≤ C.boot := Nat.cast_le.mpr (by omega)
    linarith [hb t n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  rw [blockCost_add,Nat.cast_add]
  have hl : ((C.boot-t:ℕ):ℝ) ≤ C.boot := Nat.cast_le.mpr (by omega)
  linarith [hb t (C.boot-t),ha (t+(C.boot-t)) m (by omega),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.boot-t)) hp]

end Frame

end Attainable
end
