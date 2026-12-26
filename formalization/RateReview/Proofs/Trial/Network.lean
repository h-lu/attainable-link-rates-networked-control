module

public import RateReview.Proofs.Trial.Alerts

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


def graph : Net := ⟨7,[(0,2),(0,3),(1,2),(1,3),(0,4),(0,5),(0,6)]⟩
def hub : Branch.Hub graph :=
  ⟨by unfold GraphOK; decide, by decide,(0,2),by decide,by decide⟩

def channel (i : ℕ) := decide (i ≠ 0 ∧ i ≠ 3)
def chosen (D : Solver R) (a : Option (Cmd D)) (b : Bool) :=
  (a.map (fun c => flag D c b)).getD false

def spending (D : Solver R) (a : Option (Cmd D)) : Prop := ∃ c, a = some c ∧ now D c = .spend

def size (D : Solver R) (S : Style b) (lo : Bool) (a : Call (Cmd D)) (i : ℕ) :=
  if i < 4 then (if lo then 1 else Dial.peak P (chosen D a.1 (channel i)))
  else if i < 6 then (if S.alert a (decide (i=5)) then 2 else 1)
  else if i = 6 then (if spending D a.1 then 2 else 1) else 2

theorem bound (D : Solver R) (S : Style b) (lo : Bool) (a : Call (Cmd D)) (i : ℕ) :
    1 ≤ size D S lo a i ∧ size D S lo a i ≤ P := by
  have := R.high
  unfold size Dial.peak
  split_ifs <;> omega

def plan (D : Solver R) (S : Style b) (lo : Bool) :=
  hub.plan (fun a i => size D S lo a i) R.high (fun a i => bound D S lo a i)

theorem realized (D : Solver R) (S : Style b) (lo : Bool) (a) (e : Link hub.net) :
    (plan D S lo).size a e = size D S lo a e := by
  change hub.lift (fun i => size D S lo a i) e = _
  unfold Branch.Hub.lift
  split
  · rfl
  next h =>
    change ¬e.val < 7 at h
    rw [size,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

def base (S : Style b) (i : ℕ) : ℚ :=
  if i < 4 then 0 else if i < 6 then S.price (decide (i=5)) else if i=6 then 0 else 1

theorem base_pos (S : Style b) (i : ℕ) : 0 ≤ base S i := by
  unfold base
  split_ifs <;> first | exact S.nonneg _ | norm_num

def rates (R : Prices P) (S : Style b) (lo : Bool) (j i : ℕ) : ℝ :=
  if i < 4 then (if lo then 0 else R.budget j (channel i)) else (base S i : ℝ)

theorem rates_pos (R : Prices P) (S : Style b) (lo : Bool) (j i) :
    0 ≤ rates R S lo j i := by
  unfold rates
  split_ifs
  · exact le_rfl
  · exact R.nonnegative ..
  exact Rat.cast_nonneg.mpr (base_pos ..)

def Bill (D : Solver R) (S : Style b) (lo : Bool) (j : ℕ)
    (z : ℕ → Guard.Call (Cmd D)) (B : ℝ) :=
  ∀ i : ℕ, i < 11 → Limit (fun t => top (size D S lo (z t) i)) (rates R S lo j i) B

@[simp] theorem cost_one : top 1 = 0 := by simp [top]
@[simp] theorem cost_two : top 2 = 1 := by simp [top]

theorem alert_size (a : Call (Cmd D)) {i} (hl : 4 ≤ i) (hh : i < 6) :
    top (size D S lo a i) = S.bill a (decide (i=5)) := by
  rw [size,ite_eq_right (not_lt.mpr hl),ite_eq_left hh,Style.bill]
  split <;> simp

theorem spend_size (a : Call (Cmd D)) :
    top (size D S lo a 6) = if spending D a.1 then 1 else 0 := by
  simp only [size,show ¬6<4 by decide,show ¬6<6 by decide,ite_false,ite_true]
  split <;> simp

end Trial

end Attainable
end
