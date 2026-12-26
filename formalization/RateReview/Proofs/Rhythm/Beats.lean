module

public import RateReview.Proofs.Dial.Period
public import RateReview.Proofs.Scroll.Control

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rhythm
open Effective QE Grid Necessity Reel

variable {d : ℕ} {i : Fin d} {k m t n a : ℕ} {q : RatVec d}

abbrev Column (d : ℕ) := Fin d → Bool
abbrev Output (d : ℕ) := Option (Column d)

def cost (i : Fin d) : Output d → ℝ
  | none => 1
  | some y => Dial.bit (y i)

@[simp] theorem cost_none (i : Fin d) : cost i none = 1 := rfl

theorem cost_unit (i : Fin d) (y : Output d) : 0 ≤ cost i y ∧ cost i y ≤ 1 := by
  cases y with
  | none => simp
  | some y => cases h : y i <;> simp [cost,Dial.bit,h]

def other (a : Fraction) := addF (natF 1) (negF a)

theorem other_eq (a : Fraction) : (rat (other a) : ℝ) = 1-(rat a:ℝ) := by
  simp [other,natF,rat_addF,rat_negF,sub_eq_add_neg]
  norm_num [rat]

def letter (q : RatVec d) (t : ℕ) : Column d := fun i => !Dial.beat (other (q i)) t
def period (q : RatVec d) := ∏ i, den (other (q i))
def bits (q : RatVec d) (i : Fin d) (t) := Dial.bit (letter q t i)

@[fun_prop] theorem pr_other : Primrec other := by unfold other; fun_prop

@[fun_prop] theorem pr_letter :
    Primrec (fun z : RatVec d × ℕ => letter z.1 z.2) := by
  apply pr_vec; intro i
  exact (Primrec.dom_finite Bool.not).comp
    (Dial.pr_beat.comp ((pr_other.comp ((pr_get i).comp .fst)).pair .snd))

theorem pr_prod {X : Type} [Primcodable X] {p : X → Fin d → ℕ}
    (h : ∀ i, Primrec fun x => p x i) (s : Finset (Fin d)) :
    Primrec (fun x => ∏ i ∈ s, p x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := X) 1)
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using PR.nmul.comp ((h a).pair ih)

@[fun_prop] theorem pr_period : Primrec (period (d := d)) :=
  pr_prod (d := d) (X := RatVec d) (p := fun q i => den (other (q i))) (fun i =>
    pr_den.comp (pr_other.comp (pr_get i))) Finset.univ

theorem pos (q : RatVec d) : 0 < period q := Finset.prod_pos (fun _ _ => Nat.succ_pos _)

theorem periodic (q : RatVec d) : Function.Periodic (letter q) (period q) := by
  intro t
  funext i
  obtain ⟨s,hs⟩ := Finset.dvd_prod_of_mem (fun j => den (other (q j))) (Finset.mem_univ i)
  have hh := (Dial.periodic (other (q i))).nat_mul s t
  rw [Nat.cast_id,mul_comm,← hs] at hh
  exact congrArg Bool.not hh

theorem lap (q : RatVec d) (t) :
    front (cycle (initial (letter q) (period q))) t = some (letter q t) := by
  rw [Reel.lap,length_initial]
  simp [initial,Nat.mod_lt t (pos q),Dial.mod_period (periodic q)]

def unit (q : RatVec d) := ∀ i, 0 ≤ point q i ∧ point q i ≤ 1

theorem dual (h : unit q) (i) :
    0 ≤ rat (other (q i)) ∧ rat (other (q i)) ≤ 1 := by
  have hi := h i
  unfold point at hi
  suffices 0 ≤ (rat (other (q i)) : ℝ) ∧ (rat (other (q i)) : ℝ) ≤ 1 by exact_mod_cast this
  rw [other_eq]; constructor <;> linarith

theorem rounded (h : unit q) (i a n) :
    blockCost (bits q i) a n =
      n - ((Dial.count (other (q i)) (a+n):ℝ) - Dial.count (other (q i)) a) := by
  rw [← Dial.rounded_sum (dual h i).1 (dual h i).2]
  have he (t) : bits q i t = 1 - (Dial.bit ∘ Dial.beat (other (q i))) t := by
    cases hx : Dial.beat (other (q i)) t <;> simp [bits,letter,hx,Dial.bit]
  simp [blockCost,he,Finset.sum_sub_distrib]

theorem lower (h : unit q) (i n) :
    n * point q i ≤ blockCost (bits q i) 0 n := by
  rw [rounded h,zero_add,show Dial.count _ 0 = 0 by simp [Dial.count],point]
  have hh := (Dial.rounded (dual h i).1 n).1
  rw [other_eq] at hh
  push_cast; linarith

theorem upper (h : unit q) (i a n) :
    blockCost (bits q i) a n ≤ n * point q i + 1 := by
  rw [rounded h,point]
  have hh := (Dial.rounded (dual h i).1 (a+n)).2
  have hl := (Dial.rounded (dual h i).1 a).1
  rw [other_eq] at hh hl
  push_cast at hh; linarith

end Rhythm

end Attainable
end
