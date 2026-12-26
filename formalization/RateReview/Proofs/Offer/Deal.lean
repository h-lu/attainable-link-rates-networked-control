module

public import RateReview.Proofs.Gauge.Track

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offer
open Effective Grid Relay Scroll Rhythm Gauge Speed

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}


abbrev Debt := ℕ × ℕ × ℕ
abbrev Deal (d : ℕ) := Band d × Bool × Bool × Bool × Debt
abbrev nom (x : Deal d) := x.2.1
abbrev done (x : Deal d) := x.2.2.1
abbrev arm (x : Deal d) := x.2.2.2.1
abbrev debt (x : Deal d) := x.2.2.2.2
abbrev idx (x : Deal d) := (debt x).1
abbrev code (x : Deal d) := (debt x).2.1
abbrev fee (x : Deal d) := (debt x).2.2

def Pay {I J A C : Type} [Fintype I] [Fintype J] (M : Meter I A) (P : Meter J C) (x : Deal d) (t : ℕ) :=
  arm x = true → M.SafeFor (idx x) t ∧ P.SafeFor (code x) t

def WellFormed (en : Bool) (l : ℕ) (x : Deal d) :=
  Good x.1 ∧ (nom x = true → en = true) ∧
  (arm x = true → nom x = true ∧ done x = true ∧ l = 1)

abbrev wall : Token := (false,false)
abbrev boot : Token := (false,true)
abbrev lhs : Token := (true,false)
abbrev rhs : Token := (true,true)

def op : Token → Op
  | (false,false) => .seal
  | (false,true) => .boot
  | (true,false) => .left
  | (true,true) => .right

def setup (x : Deal d) :=
  (if nom x then wall else boot) ::
    (List.replicate (fee x+1) boot ++ List.replicate (idx x) lhs ++ List.replicate (code x) rhs)

def offset (x : Deal d) := fee x+1

@[fun_prop] theorem pr_setup : Primrec (setup (d := d)) := by
  unfold setup nom fee idx code debt; fun_prop

variable (x : Deal d)

@[simp] theorem length : (setup x).length = offset x + (idx x+code x+1) := by
  simp [setup,offset]; omega

theorem zero_lt : 0 < (setup x).length := by rw [length]; omega

theorem header : (setup x)[0]'(zero_lt x) = if nom x then wall else boot := rfl

theorem inside {i} (h : i ≤ idx x+code x) : offset x+i < (setup x).length := by
  rw [length]; omega

theorem reset : (setup x)[offset x]'(by rw [length]; omega) = boot := by
  simp only [setup,offset,List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp),
    List.getElem_replicate]

theorem supplyL {i} (h : i < idx x) :
    (setup x)[offset x+(i+1)]'(inside x (by omega)) = lhs := by
  simp only [setup,offset,Nat.add_succ,List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by simp),
    List.getElem_replicate]

theorem supplyR {i} (h : i < code x) :
    (setup x)[offset x+(idx x+i+1)]'(inside x (by omega)) = rhs := by
  simp only [setup,offset,Nat.add_succ,List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp),List.getElem_replicate]

theorem seal_iff {i} (h : i < (setup x).length) :
    op (setup x)[i] = .seal ↔ i = 0 ∧ nom x = true := by
  cases i with
  | zero => rw [header]; split <;> simp_all [op]
  | succ i =>
    simp only [setup,List.getElem_cons_succ]
    by_cases he : i < (List.replicate (fee x+1) boot ++ List.replicate (idx x) lhs).length
    · rw [List.getElem_append_left he]
      by_cases hi : i < (List.replicate (fee x+1) boot).length
      · rw [List.getElem_append_left hi,List.getElem_replicate]; simp [op]
      rw [List.getElem_append_right (not_lt.mp hi),List.getElem_replicate]; simp [op]
    rw [List.getElem_append_right (not_lt.mp he),List.getElem_replicate]; simp [op]

end Offer

end Attainable
end
