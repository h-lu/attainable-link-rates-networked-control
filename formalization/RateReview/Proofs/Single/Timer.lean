module

public import RateReview.Proofs.Single.Demand
public import RateReview.Proofs.Finite.Machine

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Single
open Design Score


open Automata

def count (m t : ℕ) : Fin (m+1) := ⟨min m t,Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem count_next (m t) : count m ((count m t).val + 1) = count m (t+1) := by
  apply Fin.ext
  simp only [count]
  omega

theorem constant_clock {f : ℕ → ℕ} {k : ℕ} (h : ∀ t ≥ k, f t = f k) : ClockMachine f := by
  let δ (q : Fin (k+1)) := count k (q.val+1)
  have he (t : ℕ) : δ^[t] (count k 0) = count k t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',ih]; exact count_next _ _
  refine clock_rep (count k 0) δ (fun q => f q.val) (fun t => ?_)
  rw [he]
  dsimp only [count]
  rcases le_total k t with h' | h'
  · rw [min_eq_left h',h t h']
  · rw [min_eq_right h']

theorem constant_device {α : Type} {u : α → α} {f : List α → ℕ} {k N : ℕ}
    (F : ℕ → α → ℕ) (h : ∀ l a, f (l++[a]) = F (min k l.length) (u a))
    (hb : ∀ l, f l ≤ N) : Device u f := by
  let Q := Fin (k+1) × Fin (N+1)
  let q : Q := (count k 0,count N (f []))
  let step (p : Q) (a : α) : Q := (count k (p.1.val+1),count N (F p.1 a))
  have he (l : List α) :
      (l.map u).foldl step q = (count k l.length,count N (f l)) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append,List.foldl_append,ih,h]
      simp only [step,List.map_singleton,List.foldl_cons,List.foldl_nil,count_next,
        List.length_append,List.length_singleton]
      rfl
  refine device_rep q step (fun z => z.2.val) (fun l => ?_)
  rw [he]
  exact (min_eq_right (hb l)).symm

theorem rate_eq_of_constant {p : Plant} {s : Protocol p} (hs : Legal p s) (e : Edge p)
    (k m : ℕ) (h : ∀ t ≥ k, s.clock e t = m) : longRate (cost s e) = Real.logb 2 m := by
  have hc (t : ℕ) (ht : k ≤ t) : cost s e (t+1) = cost s e t := by
    rw [cost,cost,h _ (by omega),h _ ht]
  rw [periodic_rate (hs.cost_nonneg e) (hs.cost_le e) (by decide : 0 < 1) hc,
    average,blockCost_one,cost,h _ le_rfl]
  simp

def instruction (l : List A) : ℕ → Mode A
  | 0 => some none
  | i+1 => l[i]?.map some

theorem instruction_cut (l : List A) (i : ℕ) (hi : l.length < i) : instruction l i = none := by
  cases i with
  | zero => omega
  | succ j => simp [instruction,List.getElem?_eq_none (by omega : l.length ≤ j)]

theorem instruction_min (l : List A) (i : ℕ) :
    instruction l (min (l.length+1) i) = instruction l i := by
  rcases le_total (l.length+1) i with h|h
  · rw [min_eq_left h,instruction_cut _ _ (by omega),instruction_cut _ _ (by omega)]
  · rw [min_eq_right h]

theorem instruction_live (l : List A) (i : ℕ) (hi : i ≤ l.length) : instruction l i ≠ none := by
  cases i with
  | zero => exact Option.some_ne_none _
  | succ j => simp [instruction,List.getElem?_eq_getElem (show j < l.length by omega)]

end Single

end Attainable
end
