module

public import RateReview.Proofs.Dial.Period

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


def Limit (c : ℕ → ℝ) (r B : ℝ) :=
  ∀ a n : ℕ, 0 < n → blockCost c a n ≤ n*r+B

variable {c d : ℕ → ℝ} {r B m C : ℝ}

theorem cost_eq {i j n : ℕ} (h : ∀ t < n, c (i+t) = d (j+t)) :
    blockCost c i n = blockCost d j n :=
  Finset.sum_congr rfl fun t ht => h t (Finset.mem_range.mp ht)

theorem interval_le {a n : ℕ} (h : ∀ t < n, c (a+t) ≤ m) :
    blockCost c a n ≤ n*m := by
  simpa [blockCost] using (Finset.sum_le_sum (s := Finset.range n) (f := fun t => c (a+t))
    (g := fun _ => m) fun t ht => h t (Finset.mem_range.mp ht))

namespace Limit

theorem zero (h : Limit c r B) (hB : 0 ≤ B) (a n) : blockCost c a n ≤ n*r+B := by
  cases n with
  | zero => simpa
  | succ n => exact h _ _ (by omega)

theorem mono (h : Limit c r B) (hd : ∀ t, d t ≤ c t) : Limit d r B :=
  fun a _ hn => le_trans (Finset.sum_le_sum fun t _ => hd (a+t)) (h _ _ hn)

theorem shift (h : Limit c r B) (t : ℕ) : Limit (fun i => c (t+i)) r B :=
  fun a _ hn => (cost_eq (i := a) (j := t+a) (fun _ _ => (congrArg c (Nat.add_assoc ..)).symm)).le.trans
    (h _ _ hn)

theorem raise (h : Limit c r B) (hb : B ≤ C) : Limit c r C :=
  fun a n hn => (h a n hn).trans (by linarith)

theorem prepend (h : Limit (fun i => c (i+1)) r B) (hB : 0 ≤ B)
    (he : c 0 ≤ r) : Limit c r B := by
  have ha (a n) : blockCost c (a+1) n ≤ n*r+B :=
    (cost_eq (j := a) (d := fun i => c (i+1))
      (fun t _ => congrArg c (by omega))).le.trans (h.zero hB _ _)
  intro a n hn
  cases a with
  | succ a => exact ha ..
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_eq_add_one,add_comm k,blockCost_add,blockCost_one]
    push_cast
    linarith [ha 0 k]

theorem forces (h : Limit c r B) (he : ∀ n : ℕ, n*m-C ≤ blockCost c 0 n) : m ≤ r := by
  by_contra! hx
  obtain ⟨n,hn⟩ := exists_nat_gt ((B+C)/(m-r))
  have hl : (B+C)/(m-r) < (n+1:ℕ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  linarith [(div_lt_iff₀ (by linarith : 0 < m-r)).mp hl,
    he (n+1),h 0 (n+1) (by omega)]

theorem constant (h : Limit c r B) (hc : ∀ i, m ≤ c i) : m ≤ r := by
  apply h.forces (C := 0)
  intro n
  simpa [blockCost] using Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => m) (g := c) (fun t _ => hc t)

end Limit

end Dial

end Attainable
end
