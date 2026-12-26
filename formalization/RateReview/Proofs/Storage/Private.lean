module

public import RateReview.Proofs.Storage.Bounds

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score

variable {I H U : Type} [Fintype I] [Fintype H] [Nonempty H]

def encode (a : H) : Letter H := fun i => decide (a=i)
def pick : Letter H → H := Function.invFun encode

omit [Fintype H] in
@[simp] theorem pick_encode (a : H) : pick (encode a) = a := by
  refine Function.leftInverse_invFun (f := encode) ?_ _
  intro b c h
  simpa [encode] using congrFun h c |>.symm

namespace Program

variable (C : Program U H I) (R : ℕ)

def select (a : U) (n : ℕ) (e : H → ℝ) (x : Vector I) :=
  join (weight R e) (fun z => Step.run n x (C a (pick z)))

def bank : Bank U where
  E := H
  Y := I
  transform i a n e x := select C R a n e x i
  poly := by
    intro X k args e y he hy i a
    unfold select join mean
    apply expr_total
    intro z
    exact (expr_weight (f := fun _ x => e x) he _ _).mul ((C a (pick z)).expr hy i)

theorem chosen (a : U) (n : ℕ) (h : H) (x : Vector I) :
    select C R a n (fun i => pin (encode h i)) x = Step.run n x (C a h) := by
  funext i
  simp [select,join,mean,weight_exact,ite_mul]

omit [Nonempty H] in
theorem prob {e : H → ℝ} (he : ∀ i, |e i| ≤ R) : Prob (weight R e) :=
  ⟨fun _ => (weight_range he _).1,sum_weight ..⟩

theorem damped (i a n) (e : H → ℝ) (x y r) (he : ∀ i, |e i| ≤ R)
    (hr : 0 ≤ r) (hxy : ∀ i, |x i - y i| ≤ r) :
    |select C R a n e x i - select C R a n e y i| ≤ r/2 := by
  unfold select join
  rw [← Prob.sub]
  exact (prob R he).bound fun _ => Step.lip _ _ hr hxy _

theorem exact_step (a : U) (h : H) (n) (x : Vector I) (i) :
    (bank C R).transform i a n (fun j => pin (encode h j)) x =
      Step.run n x (C a h) i := congrFun (chosen C R a n h x) i

variable {n : ℕ} {u : ℕ → U} {r d : ℝ}

theorem necessity (hr : 1 ≤ r) (t : ℕ) (hb : (bank C R).Lower n u r t)
    (h : ℕ → H) (hd : d ≤ 1) (hd' : d ≤ r-1) :
    high C n u h (t+1) none ≤ 7-d := by
  let e : ℕ → H → ℝ := fun i j => pin (encode (h i) j)
  have ht : (bank C R).trajectory n u e (high C n u h) r t := by
    intro k hk (j : Option I)
    change |high C n u h (k+1) j - select C R (u k) n (fun i => pin (encode (h k) i)) (high C n u h k) j| ≤ _
    rw [high,Step.high,chosen,add_sub_cancel_left,abs_one]
    exact hr
  have he : (∀ i, Step.run n (high C n u h t) (C (u t) (h t)) (some i) = -1) →
      Step.run n (high C n u h t) (C (u t) (h t)) none + r ≤ 7 := by
    intro hy
    rw [← chosen C R]
    exact (hb e _ (by simp [e]) rfl ht
      (fun i => (exact_step ..).trans (hy i)))
  rw [high,Step.high]
  cases hw : C (u t) (h t) with
  | start | update | centered => simp only [Step.run,pair]; linarith
  | read | charge =>
    rw [hw] at he
    linarith [he (fun _ => rfl)]

theorem pass (hr : 1 ≤ r) (hb : ∀ t, (bank C R).Lower n u r t) :
    Pass C n u (min 1 (r-1)) :=
  fun h t => necessity C R hr t (hb _) h (min_le_left ..) (min_le_right ..)

end Program

end Storage

end Attainable
end
