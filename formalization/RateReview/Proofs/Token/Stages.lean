module

public import RateReview.Proofs.Token.Rate

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

def width (n s : ℕ) := (n+2)*(s+1)
def startAt (n s : ℕ) := (initial (fun i => width n i + 1) s).sum

theorem start_next (n s) : startAt n (s+1) = startAt n s + width n s + 1 := by
  simp [startAt,initial_succ,add_assoc]

@[fun_prop] theorem pr_width : Primrec (fun z : ℕ × ℕ => width z.1 z.2) := by
  unfold width; fun_prop

@[fun_prop] theorem pr_startAt : Primrec (fun z : ℕ × ℕ => startAt z.1 z.2) := by
  unfold startAt; fun_prop

theorem increasing (n) : StrictMono (startAt n) :=
  strictMono_nat_of_lt_succ fun s => by rw [start_next]; omega

theorem enough (n s) : s+1 ≤ width n s :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem exists_stage (n t) : ∃ s, t < startAt n (s+1) :=
  ⟨t,(increasing n).id_le _⟩

def stage (n t) := Nat.find (exists_stage n t)

theorem stage_upper (n t) : t < startAt n (stage n t+1) := Nat.find_spec (exists_stage n t)
theorem stage_lower (n t) : startAt n (stage n t) ≤ t := by
  cases h : stage n t with
  | zero => exact Nat.zero_le _
  | succ j =>
    exact not_lt.mp (Nat.find_min (exists_stage n t) (show j < stage n t by omega))

theorem stage_of {s} (ha : startAt n s ≤ t) (hb : t < startAt n (s+1)) : stage n t = s := by
  apply le_antisymm (Nat.find_min' (exists_stage n t) hb)
  have he := (increasing n).lt_iff_lt.mp (ha.trans_lt (stage_upper n t))
  exact Nat.le_of_lt_succ he

theorem c_stage (n) : Computable (stage n) :=
  c_min (P := fun t s => t < startAt n (s+1)) (by fun_prop) (stage_upper n)
    (fun t _ hi => Nat.find_min (exists_stage n t) hi)

def kind (n j : ℕ) : Flag := if j=0 then birth else if j=n+1 then finish else rest

def tile (n : ℕ) (f : Bits) (i : ℕ) : Stamp := (f (i/(n+2)),kind n (i%(n+2)))

def write (n : ℕ) (d : ℕ → ℕ → ℕ) : Trace := fun t =>
  let s := stage n t
  let j := t-startAt n s
  if j < width n s then some (tile n (Ternary.word (d s)) j) else none

@[fun_prop] theorem pr_kind : Primrec (fun z : ℕ × ℕ => kind z.1 z.2) := by
  unfold kind birth finish rest; fun_prop

variable {d : ℕ → ℕ → ℕ} {s : ℕ}

theorem effective (n : ℕ) (hd : Computable (fun z : ℕ × ℕ => d z.1 z.2)) :
    Computable (write n d) := by
  have h := c_stage n
  let idx := fun z : ℕ × ℕ => (z.2,(z.1-startAt n z.2)/(n+2))
  have hi : Primrec idx := by unfold idx; fun_prop
  let result := fun z : (ℕ × ℕ) × Bool =>
    if z.1.1-startAt n z.1.2 < width n z.1.2 then
      some (z.2,kind n ((z.1.1-startAt n z.1.2)%(n+2))) else none
  have hr : Primrec result := by unfold result; fun_prop
  have hw := (Ternary.c_word hd).comp (hi.to_comp.comp (Computable.id.pair h))
  exact (hr.to_comp.comp ((Computable.id.pair h).pair hw)).of_eq fun _ => rfl

theorem inside (hi : i < width n s) :
    write n d (startAt n s+i) = some (tile n (Ternary.word (d s)) i) := by
  have hu := start_next n s
  simp [write,stage_of (t := startAt n s+i) (n := n) (s := s) (by omega) (by omega),hi]

theorem reset (n d s) : write n d (startAt n s+width n s) = none := by
  simp [write,stage_of (t := startAt n s+width n s) (n := n) (s := s)
    (by omega) (by rw [start_next]; omega)]

def site (n s j : ℕ) := startAt n s+(n+2)*j

theorem at_end (n s) : site n s (s+1) = startAt n s + width n s := rfl

end Token

end Attainable
end
