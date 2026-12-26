module

public import RateReview.Proofs.Signal.Weights

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry


variable {I : Type} [Fintype I] {x : ℝ}

/-- A noisy indicator is squared near zero and never exceeds one.
A product of complements implements a finite disjunction. -/
def polish (x : ℝ) := x^2 * (2-x^2)
def anyOf (f : I → ℝ) := 1 - ∏ i, (1-f i)

@[simp] theorem polish_one : polish 1 = 1 := by norm_num [polish]
@[simp] theorem polish_zero : polish 0 = 0 := by norm_num [polish]

theorem polish_range (h : |x| ≤ 5/4) : polish x ∈ Icc (0:ℝ) 1 := by
  exact ⟨mul_nonneg (sq_nonneg _) (by linarith [Scale.abs_sq h]),
    by unfold polish; nlinarith [sq_nonneg (1-x^2)]⟩

theorem polish_le {b : ℝ} (h : |x| ≤ b) : polish x ≤ 2*b^2 := by
  unfold polish
  nlinarith [Scale.abs_sq h,sq_nonneg (x^2)]

variable {f : I → ℝ}

theorem anyOf_range (h : ∀ i, f i ∈ Icc (0:ℝ) 1) : anyOf f ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (h i).2)
    fun i _ => sub_le_self _ (h i).1),sub_le_self _
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h i).2)⟩

theorem anyOf_one {i} (h : f i = 1) : anyOf f = 1 := by
  unfold anyOf
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h,sub_self]),sub_zero]

theorem anyOf_le (h : ∀ i, f i ∈ Icc (0:ℝ) 1) : anyOf f ≤ ∑ i, f i := by
  suffices ∀ s : Finset I, 1 - ∏ i ∈ s, (1-f i) ≤ ∑ i ∈ s, f i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have he : ∏ i ∈ s, (1-f i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (h i).2) fun i _ => sub_le_self _ (h i).1
    nlinarith [(h i).1]

theorem expr_polish {X : Type} {k : ℕ} {args : X → List ℝ} {f : ℕ → X → ℝ}
    (h : Expr k args f) : Expr k args (fun n x => polish (f n x)) :=
  (h.sq.mul ((rational 2).sub h.sq)).eq fun _ _ => by norm_num [polish]

theorem expr_anyOf {X : Type} {k : ℕ} {args : X → List ℝ} {f : ℕ → X → I → ℝ}
    (h : ∀ i, Expr k args (fun n x => f n x i)) : Expr k args (fun n x => anyOf (f n x)) :=
  expr_one.sub (expr_prod fun i => expr_one.sub (h i))

structure Tune (Q K : Type) [Fintype Q] [Fintype K] where
  tol : ℝ
  pos : 0 < tol
  small : 8 * tol * (count (Q × (K → Bool)) + 1) ≤ 1
  degree : ℕ
  attenuate : (3/4 : ℝ)^degree ≤ tol^2

theorem tune_exists (Q K : Type) [Fintype Q] [Fintype K] : Nonempty (Tune Q K) := by
  let N := count (Q × (K → Bool)) + 1
  let t := 1 / (8*N)
  have h : 0 < N := by unfold N count; positivity
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (3/4:ℝ)) (by norm_num) (by norm_num)).eventually (ge_mem_nhds (pow_pos ht 2))).exists
  refine ⟨⟨t,ht,?_,r,hr⟩⟩
  change 8*t*N ≤ 1
  unfold t
  field_simp
  norm_num

variable {Q K : Type} [Fintype Q] [Fintype K]
namespace Tune

theorem le (D : Tune Q K) : D.tol ≤ 1/8 := by
  linarith [D.small,mul_nonneg D.pos.le (count_ge (Q × (K → Bool)))]

theorem degree_pos (D : Tune Q K) : 0 < D.degree := by
  by_contra! h
  have hh := D.attenuate
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
  nlinarith [D.le,D.pos]

def piece (D : Tune Q K) (R : ℕ) (x : K → ℝ) (c : Q → ℝ) (P : Q → (K → Bool) → Prop)
    (i : Q × (K → Bool)) :=
  if P i.1 i.2 then polish (c i.1) * weight R x i.2 ^ D.degree else 0

def detect (D : Tune Q K) (R : ℕ) (x : K → ℝ) (c : Q → ℝ)
    (P : Q → (K → Bool) → Prop) := anyOf (D.piece R x c P)

variable (D : Tune Q K) {R : ℕ} {u : K → ℝ} {c : Q → ℝ} {P : Q → (K → Bool) → Prop}

theorem piece_range (hx : ∀ i, |u i| ≤ R) (hc : ∀ q, |c q| ≤ 5/4)
    (i : Q × (K → Bool)) : D.piece R u c P i ∈ Icc (0:ℝ) 1 := by
  unfold piece
  split
  · have hg := polish_range (hc i.1)
    have hw := weight_range hx i.2
    exact ⟨mul_nonneg hg.1 (pow_nonneg hw.1 _),
      (mul_le_of_le_one_right hg.1 (pow_le_one₀ hw.1 hw.2)).trans hg.2⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem detect_range (hx : ∀ i, |u i| ≤ R) (hc : ∀ q, |c q| ≤ 5/4)
    (P : Q → (K → Bool) → Prop) : D.detect R u c P ∈ Icc (0:ℝ) 1 :=
  anyOf_range (D.piece_range hx hc)

theorem detect_one (R : ℕ) {q : Q} {b : K → Bool} (hc : c q = 1) (hp : P q b) :
    D.detect R (fun i => pin (b i)) c P = 1 :=
  anyOf_one (i := (q,b)) (by simp [piece,hp,hc,weight_exact])

theorem detect_low (hx : ∀ i, |u i| ≤ R) (hc : ∀ q, |c q| ≤ 5/4)
    {q : Q} (hsmall : ∀ j, j ≠ q → |c j| ≤ 2*D.tol)
    {b : K → Bool} (hr : ∀ i, ReadsBit (u i) (b i)) (hP : ¬ P q b) :
    D.detect R u c P ≤ D.tol := by
  have ht := D.pos
  refine le_trans (anyOf_le (D.piece_range hx hc)) ?_
  have hh : count (Q × (K → Bool)) * (8*D.tol^2) ≤ D.tol := by
    linarith [mul_le_mul_of_nonneg_right D.small ht.le,sq_nonneg D.tol]
  refine le_trans (Scale.all_bound ?_) hh
  intro i
  unfold piece
  split
  · next h =>
    have hw := weight_range hx i.2
    have hg := polish_range (hc i.1)
    by_cases hn : i.1 = q
    · have hne : b ≠ i.2 := by intro he; apply hP; rwa [← hn,he]
      have he := (pow_le_pow_left₀ hw.1 (weight_wrong hx hr hne) D.degree).trans D.attenuate
      exact le_trans (mul_le_of_le_one_left (pow_nonneg hw.1 _) hg.2) (by linarith [sq_nonneg D.tol])
    · exact le_trans (mul_le_of_le_one_right hg.1 (pow_le_one₀ hw.1 hw.2))
        (by linarith [polish_le (hsmall i.1 hn)])
  positivity

theorem expr_detect {X : Type} {k : ℕ} {args : X → List ℝ} {x : X → K → ℝ} {c : X → Q → ℝ}
    (hx : ∀ i, Expr k args (fun _ y => x y i)) (hc : ∀ q, Expr k args (fun _ y => c y q))
    (R : ℕ) (P) : Expr k args (fun _ y => D.detect R (x y) (c y) P) := by
  unfold detect
  apply expr_anyOf
  intro i
  unfold piece
  by_cases he : P i.1 i.2
  · simp only [he,ite_true]
    exact (expr_polish (hc i.1)).mul
      (expr_pow (expr_weight (f := fun _ => x) hx R i.2) D.degree)
  simp only [he,ite_false]
  exact expr_zero

end Tune

end Signal

end Attainable
end
