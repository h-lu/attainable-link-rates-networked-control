module

public import RateReview.Proofs.Trial.Network

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Guard Wire

variable {P n j t : ℕ} {R : Prices P} {D : Solver R} {b : Excess} {B : ℝ}
  {S : Style b} {lo : Bool} {z : ℕ → Guard.Call (Cmd D)} {u : ℕ → Cmd D}
  {f : ℕ → Move} {q : ℕ → ℕ} {τ : Attainable.Row} {Y : Kind}


theorem Bill.last (ha : Allows b B) (h : Bill D S lo j z B) :
    ∃ N, ∀ i ≥ N, (z i).1 ≠ none := by
  apply Style.last (S := S) ha
  have he (i) (hl : 4 ≤ i) (hu : i < 6) :
      Limit (fun t => S.bill (z t) (decide (i=5))) (S.price (decide (i=5))) B := by
    have hi := h i (by omega)
    simp only [alert_size _ hl hu,rates,base,not_lt.mpr hl,hu,ite_false,ite_true] at hi
    exact hi
  rintro (_|_)
  · exact he 4 le_rfl (by decide)
  exact he 5 (by decide) (by decide)

theorem Bill.spend (h : Bill D S lo j z B) : ∃ N, ∀ i ≥ N, ¬spending D (z i).1 := by
  have hi := h 6 (by decide)
  simp only [rates,base,spend_size,Nat.not_lt.mpr (show 4 ≤ 6 by decide),lt_self_iff_false,
    ite_true,ite_false,Rat.cast_zero] at hi
  obtain ⟨N,hh⟩ := last_cost hi (fun _ => by split <;> norm_num)
  exact ⟨N,fun i hi he => by simpa [he] using hh i hi⟩

theorem Bill.square (h : Bill D S false j z B) (hs : ∀ t, (z (n+1+t)).1 = some (u t)) :
    ∀ i, Limit (costs D u i) (R.budget j i) B := by
  have he (i) (hu : i < 4) : Limit (costs D u (channel i)) (R.budget j (channel i)) B := by
    have hi := (h i (by omega)).shift (n+1)
    simp only [size,rates,hu,ite_true,ite_false,Bool.false_eq_true,hs,chosen,Option.map_some,
      Option.getD_some] at hi
    exact hi
  rintro (_|_)
  · exact he 0 (by decide)
  exact he 1 (by decide)

def Funded (P : ℕ) (lo : Bool) (b : Excess) :=
  ∀ T : ℕ, ∃ B, Allows b B ∧ (lo = false → gap P ≤ B) ∧
    (b = .someFinite → 1 ≤ B ∧ (T:ℝ) ≤ B)

theorem bill (hh : Funded P lo b) (S : Style b) (h : Run D u j f q) (hs : SafeMode τ b f) :
    ∃ B, Allows b B ∧ Bill D S lo j (schedule (Branch.launch u)) B := by
  obtain ⟨T,hT⟩ := h.stages.spend hs
  obtain ⟨B,ha,hg,hB⟩ := hh (T+1)
  refine ⟨B,ha,fun i _ => ?_⟩
  by_cases hi : i < 4
  · cases lo
    · simp only [size,rates,hi,ite_true,Bool.false_eq_true,ite_false]
      apply Limit.prepend _ ha.1
      · exact ((R.inside _ _).1.trans (R.below _ _)).le
      exact (h.bounded _).raise (hg rfl)
    simp only [size,rates,hi,ite_true,cost_one]
    exact for_free (fun _ => le_rfl) ha.1
  by_cases hj : i < 6
  · simp only [alert_size _ (le_of_not_gt hi) hj,rates,base,hi,hj,ite_true,ite_false]
    exact S.expenses u ha (fun h => (hB h).1) _
  by_cases he : i = 6
  · subst i
    simp only [spend_size,rates,base,hi,hj,ite_false,ite_true,Rat.cast_zero]
    have hx (i) (hm : spending D (schedule (Branch.launch u) i).1) :
        i < T+1 ∧ b = .someFinite := by
      cases i with
      | zero => simp [spending,schedule,Branch.launch] at hm
      | succ i =>
        obtain ⟨c,hc,hc'⟩ := hm
        have he : u i = c := Option.some.inj hc
        subst c
        exact ⟨Nat.succ_lt_succ (hT i hc').1,(hT i hc').2⟩
    by_cases hb : b = .someFinite
    · apply finite_cost _ _ (hB hb).2
      · intro i; split <;> norm_num
      intro i hi'
      rw [ite_eq_right (fun h => (hx i h).1.not_ge hi')]
    apply for_free _ ha.1
    intro i
    simp [show ¬spending D (schedule (Branch.launch u) i).1 from fun h => hb (hx i h).2]
  simp only [size,rates,base,hi,hj,he,ite_false,cost_two,Rat.cast_one]
  exact for_free (fun _ => le_rfl) ha.1

end Trial

end Attainable
end
