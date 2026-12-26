module

public import RateReview.Proofs.Storage.Block

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Storage
open Design Effective Signal Score


variable {I J H U : Type} [Fintype H]

def mean (p : H → ℝ) (x : H → ℝ) := ∑ h, p h * x h
def join (p : H → ℝ) (x : H → I → ℝ) (i : I) := mean p (fun h => x h i)

structure Prob (p : H → ℝ) : Prop where
  pos : ∀ h, 0 ≤ p h
  total : ∑ h, p h = 1

namespace Prob

variable {p : H → ℝ} (hp : Prob p) {x y : H → ℝ} {a : ℝ}

theorem add (x y : H → ℝ) :
    mean p (fun i => x i + y i) = mean p x + mean p y := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem sub (x y : H → ℝ) :
    mean p (fun i => x i - y i) = mean p x - mean p y := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

theorem mul (a : ℝ) (x : H → ℝ) : mean p (fun i => a * x i) = a * mean p x := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include hp

theorem const (a : ℝ) : mean p (fun _ => a) = a := by
  rw [mean,← Finset.sum_mul,hp.total,one_mul]

theorem mono (h : ∀ i, x i ≤ y i) : mean p x ≤ mean p y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.pos i)

theorem upper (h : ∀ i, x i ≤ a) : mean p x ≤ a :=
  (hp.mono h).trans_eq (hp.const _)

theorem lower (h : ∀ i, a ≤ x i) : a ≤ mean p x :=
  (hp.const _).symm.trans_le (hp.mono h)

theorem abs (h : ∀ i, |x i| ≤ y i) : |mean p x| ≤ mean p y :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (hp.pos i)]
    exact mul_le_mul_of_nonneg_left (h i) (hp.pos i))

theorem bound (h : ∀ i, |x i| ≤ a) : |mean p x| ≤ a :=
  (hp.abs h).trans_eq (hp.const _)

end Prob

variable [Fintype I] {p : H → ℝ}

theorem Row.affine (w : Row I) (x : H → I → ℝ) :
    w.act (join p x) = mean p (fun h => w.act (x h)) := by
  simp only [Row.act,dot,join,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem Step.affine (z : Step I) (hp : Prob p) (n : ℕ) (x : H → Vector I) :
    run n (join p x) z = join p (fun i => run n (x i) z) := by
  have he (w : Row I) : w.act (data (join p x)) =
      mean p (fun i => w.act (data (x i))) := w.affine (fun i => data (x i))
  have he' (w : Row I) : w.act (fun j => data (join p x) j - 1/2) =
      mean p (fun i => w.act (fun j => data (x i) j - 1/2)) := by
    rw [← Row.affine]
    congr 1
    funext j
    simp only [data,join,Prob.sub,hp.const]
  funext i
  change _ = mean p _
  cases z <;> cases i <;> simp only [run,pair,Prob.sub,Prob.add,hp.const,he,he']
  simp only [join,div_eq_inv_mul,Prob.mul]

def Allowed (d : ℝ) (x : Vector I) :=
  ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (∀ i, |x (some i)| ≤ 1+5*a) ∧ |x none| ≤ 6-a-d

omit [Fintype I] in
theorem Allowed.mix {x : H → Vector I} {d : ℝ} (hp : Prob p) (h : ∀ i, Allowed d (x i)) :
    Allowed d (join p x) := by
  unfold Allowed at h
  choose a h₀ h₁ hy hz using h
  refine ⟨mean p a,hp.lower h₀,hp.upper h₁,fun i => ?_,?_⟩
  · exact (hp.abs (fun j => hy j i)).trans_eq (by rw [Prob.add,hp.const,Prob.mul])
  · exact (hp.abs hz).trans_eq (by rw [Prob.sub,Prob.sub,hp.const,hp.const])

omit [Fintype I] in
theorem join_flip {q : J → ℝ} [Fintype J] (x : H → J → I → ℝ) :
    join p (fun i => join q (x i)) = join q (fun j => join p (fun i => x i j)) := by
  funext k
  simp only [join,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- Each product of selector values is a sum over a finite set. An
iterated convex combination keeps the history dependence of the choices. -/
inductive Mix {J : Type} [Fintype J] (P : Vector I → Prop) : Vector I → Prop where
  | point {x} (h : P x) : Mix (J := J) P x
  | sum (p : J → ℝ) (hp : Prob p) (x : J → Vector I)
      (h : ∀ i, Mix (J := J) P (x i)) : Mix (J := J) P (join p x)

end Storage

end Attainable
end
