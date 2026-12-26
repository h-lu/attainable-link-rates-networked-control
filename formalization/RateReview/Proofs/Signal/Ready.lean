module

public import RateReview.Proofs.Signal.System

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry

open Label
variable {g : Net} {U K : Type} [Fintype K]
namespace System

variable {S : System g U K} {b : Body S.layout}


variable {k : ℕ} {args : S.State → List ℝ} {v : Site g} (h : Reads (S.plan b) v k args)

include h

theorem expr_prior (a : U) (l : S.D.Layer) (q : S.D.Q) :
    Expr k args (fun _ x => S.prior x v a l q) := by
  unfold prior
  cases S.D.source v a l with
  | none =>
    by_cases he : S.D.init v = q
    · simp only [he,ite_true]; exact expr_one
    · simp only [he,ite_false]; exact expr_zero
  | some i =>
    exact expr_one.add (((h (S.cell v i q) rfl).mul (rational (S.H:ℚ)⁻¹)).eq
      fun _ _ => by simp [div_eq_mul_inv])

theorem expr_value (a : U) (l : S.D.Layer) (P) :
    Expr k args (fun _ x => S.value x v a l P) := by
  apply Expr.mul (expr_weigh (h (S.enable v) rfl) S.R true)
  exact S.tune.expr_detect (args := args) (x := fun y i => y (S.input v i)) (c := fun x => S.prior x v a l)
    (fun i => h (S.input v i) rfl) (expr_prior h a l) S.R P

omit h

theorem expr_work (h : Reads (S.plan b) S.control k args) (a : U) (i) :
    Expr k args (S.work i a) :=
  S.B.poly S.State k args (fun x j => x (S.hidden j)) (fun x j => x (S.payload j))
    (fun j => h (S.hidden j) rfl) (fun j => h (S.payload j) (by cases j <;> rfl)) i a

theorem expr_rule (i : S.Index) (a : U) (h : Reads (S.plan b) (S.home i) k args) :
    Expr k args (S.rule i a) := by
  cases i with
  | fresh _ | aux _ => exact expr_zero
  | mem u =>
    obtain ⟨v,l,q⟩ := u
    exact ((expr_nat S.H).mul (expr_value (v := v) h a l (fun p r => S.D.step v a p r = q))).sub
      (expr_nat S.H)
  | gate j v =>
    have hg : Expr k args (fun _ _ => (S.H:ℝ)+10) :=
      (rational ((S.H:ℚ)+10)).eq fun _ _ => by norm_num
    exact (hg.mul (expr_value (v := v) h a _ (S.D.bad j v a))).sub (expr_nat S.H)
  | store i => exact expr_work h a (some i)
  | score => exact expr_work h a none

theorem expr_bit {X : Type} {k : ℕ} {args : X → List ℝ} {f : ℕ → X → ℝ}
    (hf : Expr k args f) (w : Bool) : Test k args (fun n x => ReadsBit (f n x) w) := by
  cases w
  · exact (hf.lt (rational (1/4))).iff fun _ _ => by norm_num [ReadsBit]
  · exact ((rational (-1/4)).le hf).iff fun _ _ => by norm_num [ReadsBit]

theorem ready (hg : GraphOK g) (b : Body S.layout) : Ready (S.plan b) := by
  refine ⟨hg,?_,?_,fun i a _ _ => expr_rule i a,b.formula,
    fun _ => ⟨_,b.start _ (initial_start _)⟩,fun _ => b.compact⟩
  · intro v n x
    let r : Letter K := fun i => decide (0 ≤ x (S.input v i))
    refine ⟨aCode r,aCode_lt r,?_⟩
    change ∀ i, ReadsBit _ (action (Letter K) (aCode r) i)
    rw [action_code]
    intro i
    unfold ReadsBit r
    simp only [decide_eq_true_eq]
    split <;> linarith
  · intro v y _ _ _ h
    exact test_all (fun i => expr_bit (h (S.input v i) rfl) (action (Letter K) y i))

end System

end Signal

end Attainable
end
