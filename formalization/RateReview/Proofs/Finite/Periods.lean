module

public import RateReview.Proofs.Finite.Certificate

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


abbrev Loop := Devices × ℕ × ℕ

def repeats (p : Plant) (z : Loop) := 0 < z.2.2 ∧
  ∀ e ∈ List.range p.links.length,
    tick z.1.1 (clock z.1 e,z.2.1+z.2.2) = tick z.1.1 (clock z.1 e,z.2.1)

@[fun_prop] theorem pr_repeats :
    PrimrecPred (fun z : Plant × Loop => repeats z.1 z.2) := by
  unfold repeats; fun_prop

variable {p : Plant} {D : Devices} {a m : ℕ}

theorem repeats_exists (p : Plant) (D : Devices) : ∃ a m, repeats p (D,a,m) := by
  let c := fun t (e : Edge p) =>
    (⟨tick D.1 (clock D e.val,t),Nat.lt_succ_of_le (tick_le _ _ _)⟩ : Fin (D.1+1))
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite c
  have h : ∃ i j, i < j ∧ c i = c j := by
    rcases hij.lt_or_gt with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := h
  refine ⟨i,j-i,Nat.sub_pos_of_lt hij,fun e he' => ?_⟩
  dsimp only
  rw [Nat.add_sub_of_le hij.le]
  exact congrArg Fin.val (congrFun he.symm ⟨e,List.mem_range.mp he'⟩)

theorem repeats.clock_eq (h : repeats p (D,a,m)) (e : Edge p) (t : ℕ) (ht : a ≤ t) :
    (protocol p D).clock e (t+m) = (protocol p D).clock e t := by
  have he := tick_constant _ _ (h.2 e.val (List.mem_range.mpr e.isLt)) (t-a)
  dsimp only at he
  rw [show a+m+(t-a) = t+m by omega,Nat.add_sub_of_le ht] at he
  rw [Automata.clock_eq,Automata.clock_eq,emit,emit,he]

theorem repeats.periodic (h : repeats p (D,a,m)) (e : Edge p) :
    ∀ t ≥ a, cost (protocol p D) e (t+m) = cost (protocol p D) e t := by
  intro t ht
  rw [cost,cost,h.clock_eq e t ht]

theorem repeats.rate (h : repeats p (D,a,m)) (hp : Valid p) (e : Edge p) :
    longRate (cost (protocol p D) e) = average (cost (protocol p D) e) a m :=
  periodic_rate ((legal p D hp).cost_nonneg e) ((legal p D hp).cost_le e) h.1 (h.periodic e)

theorem periodic_shift {c : ℕ → ℝ} (h : ∀ t ≥ a, c (t+m) = c t) {u : ℕ} (hu : a ≤ u)
    (n : ℕ) : blockCost c (u+m) n = blockCost c u n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [show u+m+i = u+i+m by omega,h _ (by omega)]

theorem periodic_cap {c : ℕ → ℝ} {R B : ℝ} (hm : 0 < m)
    (h : ∀ t ≥ a, c (t+m) = c t) (hr : average c a m ≤ R)
    (ht : ∀ i < a+m, ∀ n < a+m+1, 0 < n → blockCost c i n ≤ (n : ℝ) * R + B) :
    ∀ i n, 0 < n → blockCost c i n ≤ (n : ℝ) * R + B := by
  have hshift (i n : ℕ) (hn : 0 < n) (hn' : n < a+m+1) :
      blockCost c i n ≤ (n : ℝ)*R + B := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < a+m
      · exact ht _ hi _ hn' hn
      rw [show i = (i-m)+m by omega,periodic_shift h (by omega)]
      exact ih _ (by omega)
  intro i n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hh : n < a+m+1
    · exact hshift _ _ hn hh
    have h' := ih (n-m) (by omega) (by omega)
    have hper := (div_le_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp hr
    rw [show n = (n-m)+m by omega,blockCost_add,periodic_block h _ (by omega),
      Nat.cast_add,add_mul]
    linarith

end Automata

end Attainable
end
