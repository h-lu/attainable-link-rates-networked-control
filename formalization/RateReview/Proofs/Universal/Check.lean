module

public import RateReview.Proofs.Universal.Line

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Universal
open Effective Grid

open MeasureTheory PolishSpace
open scoped Topology

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ}

def one (c : Bits) (i : ℕ) := c (4*i)
def two (c : Bits) (i : ℕ) := c (4*i+2)

theorem one_eq (a z) : one (pad (weave a z)) = a := by
  funext i
  rw [one,pad,show 4*i = 2*(2*i) by omega,even,even]

theorem two_eq (a z) : two (pad (weave a z)) = z := by
  funext i
  rw [two,pad,show 4*i+2 = 2*(2*i+1) by omega,even,odd]

def identify (p : Node) (i : ℕ) : ℕ := 4*index
  (initial (fun j => p.1.getD (4*j+2) false) i, initial (fun j => p.2.getD j 0) i)

def guard (p : Node) (i : ℕ) :=
  2*i+1 ≥ p.1.length ∨ p.1.getD (2*i+1) false = marker i

def confirm (p : Node) (i : ℕ) :=
  4*i > p.1.length ∨ i > p.2.length ∨ identify p i ≥ p.1.length ∨
    p.1.getD (identify p i) false = true

def exactTest (p : Node) := ∀ i < p.1.length, guard p i ∧ confirm p i

@[fun_prop] theorem pr_marker : Primrec marker := by unfold marker; fun_prop
@[fun_prop] theorem pr_identify : Primrec (fun z : Node × ℕ => identify z.1 z.2) := by
  unfold identify; fun_prop

theorem pr_exactTest : PrimrecPred exactTest := by
  unfold exactTest guard confirm; fun_prop

def node (a : Bits) (y : ℕ → ℕ) (n : ℕ) : Node := (initial a n,initial y n)

@[simp] theorem node_left (a y n) : (node a y n).1.length = n := length_initial ..
@[simp] theorem node_right (a y n) : (node a y n).2.length = n := length_initial ..

theorem identify_eq (a y) (hi : 4*i ≤ n) :
    identify (node a y n) i = 4*index (initial (two a) i,initial y i) := by
  unfold identify node
  congr 2
  exact Prod.ext (initial_congr fun j hj => getD_initial (by omega : 4*j+2 < n) false)
    (initial_congr fun j hj => getD_initial (by omega : j < n) 0)

theorem confirms (h : Has (one a) (two a) y) (n i) : confirm (node a y n) i := by
  simp only [confirm,node_left,node_right]
  by_cases hi : 4*i ≤ n
  · rw [identify_eq a y hi]
    by_cases hk : 4*index (initial (two a) i,initial y i) < n
    · exact .inr (.inr (.inr ((getD_initial hk false).trans (h i))))
    exact .inr (.inr (.inl (le_of_not_gt hk)))
  exact .inl (lt_of_not_ge hi)

def tested (T : Node → Prop) (a : Bits) (y : ℕ → ℕ) :=
  ∀ k, T (node a y (k+1))

theorem accepts (h : Has a z y) : tested exactTest (pad (weave a z)) y := by
  intro k i _
  refine ⟨?_,confirms (by simpa only [one_eq,two_eq]) _ _⟩
  simp only [guard,node_left]
  by_cases hi : 2*i+1 < k+1
  · exact .inr ((getD_initial hi false).trans (odd ..))
  exact .inl (le_of_not_gt hi)

theorem reads (h : tested exactTest c y) : Has (one c) (two c) y := by
  intro i
  let j := 4*index (initial (two c) i,initial y i)
  let l := 4*i+j
  have hi : 4*i ≤ l+1 := by unfold l; omega
  have hj : 4*index (initial (two c) i,initial y i) < l+1 := by unfold l j; omega
  have hu := (h l i (by simp; omega)).2
  rw [confirm,node_left,node_right,identify_eq c y hi] at hu
  rw [one,← getD_initial (f := c) hj false]
  exact ((hu.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)

theorem format (h : tested exactTest c y) : c = pad (weave (one c) (two c)) := by
  have hg (i) : c (2*i+1) = marker i := by
    have hu := (h (2*i+1) i (by simp; omega)).1
    simp only [guard,node_left] at hu
    rw [← getD_initial (f := c) (Nat.lt_succ_self _) false]
    exact hu.resolve_left (by omega)
  funext i
  unfold pad weave
  split
  · unfold one two; split <;> congr 1 <;> omega
  rw [← hg]
  congr 1; omega

end Universal

end Attainable
end
