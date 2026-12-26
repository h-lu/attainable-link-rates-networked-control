module

public import RateReview.Proofs.Line.Set

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Line
open Effective Grid Rhythm Offer Offerings Ledger Universal

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ} {s t r : ℝ}
    {p : Plant} {τ : Attainable.Row} {X : Kind} {v : Vec 4}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R T : Menu 4} {f : Tape 4} {B : Amount}


open QE Rates

def vector (t : Fraction) : RatVec 4 := fun i => if i.val = 0 ∨ i.val = 3 then t else other t

@[fun_prop] theorem pr_vector : Primrec vector := by
  apply Necessity.pr_vec; intro i
  unfold vector; split_ifs
  · exact .id
  exact pr_other

@[simp] theorem point_vector (q : Fraction) : point (vector q) = split (rat q) := by
  funext i
  unfold point vector split symmetricPrices
  split
  · rfl
  exact other_eq _

theorem diff_split (s t) (i) : |split s i - split t i| = |s - t| := by
  simp only [split,symmetricPrices]
  split
  · rfl
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

def column (b : Bool) : Necessity.Column 1 := fun _ => b
def upto (l : List Bool) := Necessity.upperDigit (0 : Fin 1) (l.map column)
def center (u : Bool) (l : List Bool) := addF (start u) (mulF (epsF 5) (upto l))
def rates (u : Bool) (l : List Bool) := bump (vector (center u l)) (l.length+4)

@[fun_prop] theorem pr_upto : Primrec upto := by
  have hc : Primrec column := Necessity.pr_vec fun _ => .id
  unfold upto; fun_prop

@[fun_prop] theorem pr_center (u) : Primrec (center u) := by unfold center; fun_prop

@[fun_prop] theorem pr_rates (u) : Primrec (rates u) := by unfold rates; fun_prop

theorem upto_bounds (c n) : value c ≤ (rat (upto (initial c n)) : ℝ) ∧
    (rat (upto (initial c n)) : ℝ) ≤ value c + tolerance n := by
  have hn : BinaryName (column ∘ c) (fun _ => value c) := Necessity.binary_iff.mpr fun _ => rfl
  rw [upto,map_initial]
  exact Necessity.upperDigit_bounds hn 0 n

theorem segment_coord (u c) : coord u c ∈ segment := by
  cases u
  · rw [coord_false]; constructor <;> linarith [Universal.nonneg c,le_one c]
  constructor <;> linarith [(coord_mem c).1,(coord_mem c).2]

theorem close (u c n) :
    |(rat (center u (initial c n)) : ℝ) - coord u c| ≤ tolerance (n+5) := by
  rw [center,rat_addF,rat_mulF,Rat.cast_add,Rat.cast_mul,epsF_val,coord,abs_le]
  have hp : tolerance 5 = 1/32 := by norm_num [tolerance]
  rw [hp]
  have hh : tolerance (n+5) = tolerance n / 32 := by norm_num [tolerance,pow_add]; ring
  rw [hh]
  constructor <;> linarith [upto_bounds c n,tolerance_pos n]

theorem sandwich (u c n i) :
    split (coord u c) i + tolerance (n+5) ≤ point (rates u (initial c n)) i ∧
    point (rates u (initial c n)) i ≤ split (coord u c) i + tolerance (n+3) := by
  have ha := close u c n
  rw [← diff_split _ _ i,abs_le] at ha
  simp only [rates,point_bump,point_vector,length_initial]
  rw [Slow.tol_half (n+4)] at ha ⊢
  rw [Slow.tol_half (n+3)] at ha ⊢
  constructor <;> linarith [tolerance_pos (n+3)]

theorem good (u l) : Good (steady (rates u l)) := by
  let c i := l.getD i false
  have hx := inside (segment_coord u c)
  have hh (i) := sandwich u c l.length i
  rw [show initial c l.length = l from initial_getD _ _] at hh
  have hu : unit (rates u l) := by
    intro i
    have he : tolerance (l.length+3) ≤ 1/8 := by
      convert Slow.tol_down (Nat.le_add_left 3 l.length) using 1
      norm_num [tolerance]
    have hl := hx i
    norm_num [h] at hl
    constructor <;> linarith [hh i,tolerance_pos (l.length+5)]
  exact ⟨hu,hu,le_rfl⟩

theorem funded (u l) : Inside K (point (rates u l)) (tolerance (l.length+5)) := by
  let c i := l.getD i false
  refine ⟨_,member (segment_coord u c),fun i => ?_⟩
  have hh := (sandwich u c l.length i).1
  rwa [show initial c l.length = l from initial_getD _ _] at hh

end Line

end Attainable
end
