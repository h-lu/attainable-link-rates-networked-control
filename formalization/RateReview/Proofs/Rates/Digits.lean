module

public import RateReview.Proofs.Rates.Upper

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Name
open Necessity

variable {l : List ℕ} {a : ℕ → ℕ} {c : Fraction} {t : ℕ}

def digit (d : ℕ) (n : ℕ) := decode (blank d) n.unpair.2.unpair.2.unpair.1

def sub (d : ℕ) (c : Fraction) (l : List ℕ) : RatVec d := fun i =>
  let q := upperDigit i (l.map (digit d))
  if (rat q : ℝ) ≤ rat c then q else c

def offer (d : ℕ) (c : Fraction) (t : ℕ) (l : List ℕ) :=
  bump (sub d c l) (t+l.length)

def cost (d : ℕ) (c : Fraction) (t : ℕ) (l : List ℕ) :=
  bump (offer d c t l) (t+l.length)

@[fun_prop] theorem pr_digit : Primrec (digit d) := by unfold digit; fun_prop

@[fun_prop] theorem pr_sub (d c) : Primrec (sub d c) := by
  apply pr_vec; intro i
  have hu : Primrec fun l : List ℕ => upperDigit i (l.map (digit d)) := by fun_prop
  exact Primrec.ite (pr_rat_le.comp (hu.pair (.const c))) hu (.const _)

@[fun_prop] theorem pr_offer (d c t) : Primrec (offer d c t) := by unfold offer; fun_prop

@[fun_prop] theorem pr_cost (d c t) : Primrec (cost d c t) := by unfold cost; fun_prop

theorem sub_eq (d c l i) : point (sub d c l) i =
    min (rat (upperDigit i (l.map (digit d))) : ℝ) (rat c : ℝ) := by
  unfold point sub
  dsimp only
  split
  · next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (le_of_not_ge h)).symm

theorem cost_eq (d c t l i) : point (cost d c t l) i =
    point (sub d c l) i + tolerance (t+l.length) * 2 := by
  simp only [cost,offer,point_bump]; ring

def value (d : ℕ) (a : ℕ → ℕ) : Vec d := fun i =>
  Real.ofDigits (fun k => binaryDigit (digit d (a k) i))

theorem name (d a) : BinaryName (digit d ∘ a) (value d a) :=
  binary_iff.mpr fun _ => rfl

theorem sub_bounds (h : BinaryName (digit d ∘ a) x) (n c i) :
    min (x i) (rat c : ℝ) ≤ point (sub d c (initial a n)) i ∧
    point (sub d c (initial a n)) i ≤ x i + tolerance n := by
  rw [sub_eq,map_initial]
  have hh := upperDigit_bounds h i n
  exact ⟨min_le_min hh.1 le_rfl,(min_le_left ..).trans hh.2⟩

theorem initial_list {Y : Type} (y : Y) (l : List Y) :
    initial (fun i => l.getD i y) l.length = l := by
  apply List.ext_getElem
  · simp
  intro i h h'
  simp [initial,List.getD,h']

theorem good (hc : 0 < rat c) (ht : (rat c : ℝ)+tolerance t*3 < 1) (d l) :
    Good (steady (cost d c t l)) := by
  let u := fun i => l.getD i 0
  have hv : unit (cost d c t l) := by
    intro i
    have hh := (sub_bounds (name d u) l.length c i).1
    rw [show initial u l.length = l from initial_list 0 l] at hh
    rw [cost_eq]
    have hp := tolerance_pos (t+l.length)
    constructor
    · have hz : 0 ≤ point (sub d c l) i :=
        (le_min (Real.ofDigits_nonneg _) (show (0:ℝ) ≤ rat c by exact_mod_cast hc.le)).trans hh
      linarith
    have hm := (sub_eq d c l i).le.trans (min_le_right ..)
    linarith [Slow.tol_down (Nat.le_add_right t l.length)]
  exact ⟨hv,hv,le_rfl⟩

end Name

end Rates

end Attainable
end
