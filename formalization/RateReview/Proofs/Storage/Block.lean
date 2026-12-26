module

public import RateReview.Proofs.Signal.Structure
public import RateReview.Proofs.Score.Dot

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score


variable {I J X : Type} [Fintype I] [Fintype J]

abbrev Vector (I : Type) := Option I → ℝ
def data (y : Vector I) (i : I) := y (some i)
def pair (z : ℝ) (v : I → ℝ) : Vector I
  | none => z
  | some i => v i

omit [Fintype I] in
@[simp] theorem data_pair (z : ℝ) (v : I → ℝ) : data (pair z v) = v := rfl

structure Row (I : Type) [Fintype I] where
  w : I → ℚ
  pos : ∀ i, 0 ≤ w i
  small : ∑ i, w i ≤ 1/4

namespace Row

variable (w : Row I) {x y : I → ℝ} {d : ℝ}

def act (x : I → ℝ) := dot w.w x

theorem monotone : Monotone w.act := fun _ _ h => dot_mono w.pos h

theorem bound (hd : 0 ≤ d) (h : ∀ i, |x i| ≤ d) : |w.act x| ≤ d/4 := by
  simpa [act,div_eq_inv_mul] using dot_abs w.pos w.small hd h

theorem offset (hd : 0 ≤ d) (h : ∀ i, x i ≤ y i + d) :
    w.act x ≤ w.act y + d/4 := by
  simpa [act,div_eq_inv_mul] using dot_upper w.pos w.small hd h

theorem lip (hd : 0 ≤ d) (h : ∀ i, |x i - y i| ≤ d) :
    |w.act x - w.act y| ≤ d/4 := by
  unfold act dot
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact w.bound hd h

theorem expr {k : ℕ} {args : X → List ℝ} {v : X → I → ℝ}
    (h : ∀ i, Expr k args (fun _ x => v x i)) :
    Expr k args (fun _ x => w.act (v x)) := by
  unfold act dot
  apply expr_total
  intro i
  exact (rational (w.w i)).mul (h i)

def nil : Row I := ⟨0,by simp,by simp⟩

def hold (i : I) : Row I :=
  ⟨fun j => if j=i then 1/4 else 0, by intro j; split <;> norm_num, by simp⟩

@[simp] theorem nil_act (x : I → ℝ) : nil.act x = 0 := by simp [act,dot,nil]

@[simp] theorem hold_act (i : I) (x : I → ℝ) : (hold i).act x = x i / 4 := by
  simp [act,dot,hold,apply_ite Rat.cast,ite_mul,div_eq_inv_mul]

end Row

/-- A datum which can be placed into the equations of the compiled
plant as a rational coefficient depending on the instance. -/
structure Value where
  val : ℕ → ℚ
  encoded : CodedRat val
  unit : ∀ n, |(val n : ℝ)| ≤ 1

def zero : Value := ⟨fun _ => 0,coded_const _,by simp⟩

/-- The finite controller chooses an instruction. A private selector may
resolve different alternatives of that instruction on each tick. -/
inductive Step (I : Type) [Fintype I] where
  | start (V : I → Value)
  | update (M : I → Row I)
  | centered (M : I → Row I)
  | read (w : Row I) (b : Value)
  | charge

namespace Step
def off : Step I := start (fun _ => zero)
def boundary : Step I := read .nil zero
def pause : Step I := update .hold

def run (n : ℕ) (y : Vector I) : Step I → Vector I
  | start V => pair 0 (fun i => (V i).val n - (1:ℝ))
  | update M => pair 0 (fun i => (M i).act (data y) - 1)
  | centered M => pair 0 (fun i => (M i).act (fun j => data y j - 1/2) - 1/2)
  | read w b => pair (6 + w.act (data y) - (b.val n : ℝ)) (fun _ => -1)
  | charge => pair (y none / 2 + 5/2) (fun _ => -1)

variable (z : Step I) (n : ℕ)

theorem lip {x y : Vector I} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - y i| ≤ r) (i) :
    |run n x z i - run n y z i| ≤ r/2 := by
  have he (w : Row I) : |w.act (data x) - w.act (data y)| ≤ r/2 :=
    (w.lip hr fun i => h (some i)).trans (by linarith)
  have he' (w : Row I) : |w.act (fun i => data x i - 1/2) -
      w.act (fun i => data y i - 1/2)| ≤ r/2 :=
    (w.lip hr fun i => by simpa only [data,sub_sub_sub_cancel_right] using h (some i)).trans
      (by linarith)
  simp only [one_div] at he'
  cases z <;> cases i <;> simp [run,pair,he,he'] <;> try positivity
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr
  exact h _

theorem expr {k : ℕ} {args : X → List ℝ} {v : X → Vector I}
    (h : ∀ i, Expr k args (fun _ x => v x i)) (i) :
    Expr k args (fun n x => run n (v x) z i) := by
  have he (w : Row I) : Expr k args (fun _ x => w.act (data (v x))) :=
    w.expr fun i => h (some i)
  have hm : Expr k args (fun _ _ => -1) := (integer (-1)).eq fun n x => by norm_num
  cases z with
  | start V =>
    cases i with
    | none => exact expr_zero
    | some i => exact (V i).encoded.expr.sub expr_one
  | update M =>
    cases i with
    | none => exact expr_zero
    | some i => exact (he (M i)).sub expr_one
  | centered M =>
    cases i with
    | none => exact expr_zero
    | some i =>
      have hh : Expr k args (fun _ _ => (1:ℝ)/2) := (rational (1/2)).eq fun _ _ => by norm_num
      exact ((M i).expr (v := fun x j => data (v x) j - 1/2)
        (fun j => (h (some j)).sub hh)).sub hh
  | read w b =>
    cases i with
    | none =>
      exact (((expr_nat 6).add (he w)).sub b.encoded.expr).eq fun n x => by
        norm_num [run,pair]
    | some => exact hm
  | charge =>
    cases i with
    | none =>
      exact (((h none).mul (rational (1/2))).add (rational (5/2))).eq fun n x => by
        norm_num [run,pair]; ring
    | some => exact hm

end Step

end Storage

end Attainable
end
