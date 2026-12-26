module

public import RateReview.Proofs.Index.Pulse

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}


open QE Rates Scroll

def number (n : ℕ) := addF (epsF 1) (epsF (n+4))
def real (n : ℕ) := (rat (number n) : ℝ)

@[fun_prop] theorem pr_number : Primrec number := by unfold number; fun_prop

theorem value (n : ℕ) : real n = 1/2+tolerance (n+4) := by
  rw [real,number,rat_addF,Rat.cast_add,epsF_val,epsF_val]
  norm_num [tolerance]

theorem above (n) : 1/2 < real n := by rw [value]; linarith [tolerance_pos (n+4)]

theorem small (n) : real n ∈ segment := by
  have he := Slow.tol_down (Nat.le_add_left 4 n)
  rw [value]
  rw [show tolerance 4 = 1/16 by norm_num [tolerance]] at he
  constructor <;> linarith [tolerance_pos (n+4)]

theorem injective : Function.Injective real := by
  have hh (a b) (h : a < b) : real b < real a := by
    rw [value,value]
    have he := Slow.tol_down (show a+4+1 ≤ b+4 by omega)
    rw [Slow.tol_half (a+4)] at he
    linarith [tolerance_pos (a+4)]
  intro a b he
  rcases lt_trichotomy a b with h|h|h
  · exact ((hh _ _ h).ne he.symm).elim
  · exact h
  exact ((hh _ _ h).ne he).elim

theorem left (j x) : Line.price j x < 1/2 := by
  rw [Line.price]
  cases Line.side j with
  | false =>
    rw [Universal.coord_false]; linarith [Universal.le_one (Line.letters x)]
  | true => linarith [(Universal.coord_mem (Line.letters x)).2]

def tag (j : ℕ) := j.unpair.1
def family (j : ℕ) := (tag j).unpair.1
def instanceOf (j : ℕ) := (tag j).unpair.2
def witness (j : ℕ) := j.unpair.2
def key (i n a : ℕ) := Nat.pair (Nat.pair i n) a

@[simp] theorem tag_key (i n a) : tag (key i n a) = Nat.pair i n := by simp [tag,key]
@[simp] theorem family_key (i n a) : family (key i n a) = i := by simp [family]
@[simp] theorem instance_key (i n a) : instanceOf (key i n a) = n := by simp [instanceOf]
@[simp] theorem witness_key (i n a) : witness (key i n a) = a := by simp [witness,key]

theorem key_of (h : tag j = Nat.pair i n) : j = key i n (witness j) := by
  rw [key,← h,tag,witness,Nat.pair_unpair]

def delay (j k : ℕ) :=
  if family j = 1 then rise (instanceOf j) (witness j) k else k

theorem delay_le (j k) : delay j k ≤ k := by
  unfold delay
  split
  · exact below ..
  exact le_rfl

def bid (j : ℕ) := Line.vector (number (tag j))
def stage (j k : ℕ) := bump (bid j) (delay j k+4)

@[simp] theorem bid_value (j : ℕ) : point (bid j) = split (real (tag j)) :=
  Line.point_vector _

@[simp] theorem stage_value (j k i) : point (stage j k) i =
    split (real (tag j)) i + tolerance (delay j k+4) := by rw [stage,point_bump,bid_value]

theorem bid_unit (j) : unit (bid j) := by
  intro i
  rw [bid_value]
  exact ⟨Line.nonneg (small _) i,(Line.inside (small _) i).2.trans (by norm_num [Line.h])⟩

theorem stage_unit (j k) : unit (stage j k) := by
  intro i
  rw [stage_value]
  have hh : split (real (tag j)) i ≤ 3/4 := by
    simpa [Line.h] using (Line.inside (small (tag j)) i).2
  have hl := Slow.tol_down (Nat.le_add_left 4 (delay j k))
  rw [show tolerance 4 = 1/16 by norm_num [tolerance]] at hl
  exact ⟨add_nonneg (Line.nonneg (small _) i) (tolerance_pos _).le,by linarith⟩

end Index

end Attainable
end
