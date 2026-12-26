module

public import RateReview.Proofs.Trial.Ratio

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Score Storage Slow

variable {I J : Type} [Fintype I] (M : Machine I J (1/4)) {lo : Bool}
  {n l t k m : ℕ} {v : ℕ → Stage} {f : ℕ → Move} {q : ℕ → ℕ} {d : ℝ}


abbrev Space (I : Type) := Aux ⊕ I
abbrev Private (J : Type) := Bool × Option J

def left (w : Storage.Row Aux) : Storage.Row (Space I) where
  w := Sum.elim w.w (fun _ => 0)
  pos := by rintro (i|i); exact w.pos i; exact le_rfl
  small := by simpa [Fintype.sum_sum_type] using w.small

def right (w : Storage.Row I) : Storage.Row (Space I) where
  w := Sum.elim (fun _ => 0) w.w
  pos := by rintro (i|i); exact le_rfl; exact w.pos i
  small := by simpa [Fintype.sum_sum_type] using w.small

def aux (x : Storage.Vector (Space I)) (i) := x (some (.inl i))
def col (x : Storage.Vector (Space I)) (i) := x (some (.inr i))

theorem act_left (w : Storage.Row Aux) (x : Storage.Vector (Space I)) :
    (left w).act (data x) = w.act (aux x) := by
  simp [Storage.Row.act,dot,left,Fintype.sum_sum_type,Storage.data,aux]

theorem act_right (w : Storage.Row I) (x : Storage.Vector (Space I)) :
    (right w).act (data x) = w.act (col x) := by
  simp [Storage.Row.act,dot,right,Fintype.sum_sum_type,Storage.data,col]

def firstCol (i : I) : Value :=
  ⟨fun _ => M.initialQ 0 i,coded_const _,fun _ => (Storage.beginAt M i).unit 0⟩

def feed (a : Option J) : Step (Space I) :=
  .update (Sum.elim (fun _ => .nil) (fun i => right (forward M a i)))

def program (lo : Bool) : Program Stage (Private J) (Space I)
  | .reset,_ => .start (Sum.elim origin (fun _ => Storage.zero))
  | .read,h => if lo && h.1 then .read (left (test false)) accuracy
    else .update (Sum.elim (fun i => left (slowDown i)) (fun _ => .nil))
  | .stop,_ => if lo then .read (left (test true)) accuracy else .off
  | .charge,_ => .charge
  | .beginScore,_ => .start (Sum.elim (fun _ => Storage.zero) (firstCol M))
  | .plus,_ => feed M none
  | .search,h => match h.2 with
    | some a => feed M (some a)
    | none => .read (right (positive M)) Storage.zero
  | .pause,_ | .spend,_ => .pause

def X (lo : Bool) (n : ℕ) (v : ℕ → Stage) (h : ℕ → Private J) : ℕ → Storage.Vector (Space I)
  | 0 => Step.high n 0 (program M lo .reset (false,none))
  | i+1 => Step.high n (X lo n v h i) (program M lo (v i) (h i))

def Pass (lo : Bool) (n : ℕ) (v : ℕ → Stage) (d : ℝ) :=
  ∀ h t, X M lo n v h t none ≤ 7-d

variable {M} {h : ℕ → Private J}

theorem score₀ (h) : X M lo n v h 0 none = 1 := by rw [X,program,Step.high_start]; rfl

theorem aux₀ (h) : aux (X M lo n v h 0) = sample n 0 := by
  rw [X,program,Step.high_start]; exact funext (fresh n)

theorem aux_continue (hv : v t = .read) (hh : ¬ (lo && (h t).1) = true) :
    aux (X M lo n v h (t+1)) = fun i => (slowDown i).act (aux (X M lo n v h t)) := by
  rw [X,hv,program,ite_eq_right hh,Step.high_update]
  exact funext fun i => act_left _ _

theorem aux_read (hv : v t = .read) (hh : (h t).1 = true) :
    X M true n v h (t+1) none =
      7 + (test false).act (aux (X M true n v h t)) - slack n := by
  rw [X,hv,program,hh,Bool.and_self,ite_eq_left rfl,Step.high_read,act_left,accurate]; rfl

theorem aux_stop (hv : v t = .stop) :
    X M true n v h (t+1) none =
      7 + (test true).act (aux (X M true n v h t)) - slack n := by
  rw [X,hv,program,ite_eq_left rfl,Step.high_read,act_left,accurate]; rfl

theorem charge (hv : v t = .charge) :
    X M lo n v h (t+1) none = X M lo n v h t none / 2 + 7 / 2 := by
  rw [X,hv,program,Step.high_charge]; rfl

end Trial

end Attainable
end
