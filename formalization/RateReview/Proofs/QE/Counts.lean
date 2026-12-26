module

public import RateReview.Proofs.QE.Sampling

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


variable {ι : Type}

def testTerms (u v : ι) (m : ι → ι → ι) (t : ι × ℤ) : List ι :=
  let a := t.1
  let b := m a a
  if t.2 = 0 then [u,u,m v b,m v b] else
  if t.2 = 1 then [b,a] else
  if t.2 = -1 then [b,m v a] else []

def crossTerms (m : ι → ι → ι) (A B : List ι) : List ι :=
  A.flatMap fun a => B.map (m a)

/-- Products of sign tests. Each test contributes either 0 or 2. -/
def expansion (u v : ι) (m : ι → ι → ι) (L : Tests ι) : List ι :=
  L.foldr (fun t R => crossTerms m (testTerms u v m t) R) [u]

variable {q : ι → RP} {u v : ι} {m : ι → ι → ι}

theorem test_terms_sum (hu : q u = 1) (hv : q v = -1) (hm : ∀ i j, q (m i j) = q i * q j)
    (x : ℝ) (t : ι × ℤ) : ((testTerms u v m t).map (fun i => sig (q i) x)).sum =
    if sig (q t.1) x = t.2 then 2 else 0 := by
  have hn : sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
  rcases (sign ((q t.1).eval x)).trichotomy with h | h | h <;>
    unfold testTerms <;> dsimp only <;> split_ifs <;>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sig,hm,hu,hv,
      eval_mul,eval_neg,eval_one,sign_mul,hn,sign_one,h,coe_mul,
      coe_neg,coe_one,coe_zero] at * <;> omega

theorem cross_terms_sum (hm : ∀ i j, q (m i j) = q i * q j)
    (x : ℝ) (A B : List ι) : ((crossTerms m A B).map (fun i => sig (q i) x)).sum =
    (A.map (fun i => sig (q i) x)).sum * (B.map (fun i => sig (q i) x)).sum := by
  induction A with
  | nil => simp [crossTerms]
  | cons a A ih =>
    rw [show crossTerms m (a::A) B = B.map (m a) ++ crossTerms m A B from List.flatMap_cons,
      List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,add_mul,List.map_map]
    simp only [Function.comp_def,sig,hm,eval_mul,sign_mul,coe_mul,List.sum_map_mul_left]

theorem expansion_sum (hu : q u = 1) (hv : q v = -1) (hm : ∀ i j, q (m i j) = q i * q j)
    (x : ℝ) (L : Tests ι) : ((expansion u v m L).map (fun i => sig (q i) x)).sum =
    if atPoint L q x then 2^L.length else 0 := by
  induction L with
  | nil => simp [atPoint,checks,expansion,sig,hu]
  | cons a L ih =>
    change ((crossTerms m (testTerms u v m a) (expansion u v m L)).map _).sum = _
    rw [cross_terms_sum hm,test_terms_sum hu hv hm,ih]
    rw [show atPoint (a::L) q x ↔ sig (q a.1) x = a.2 ∧ atPoint L q x by
      simp [atPoint,checks],List.length_cons,pow_succ']
    split_ifs <;> simp_all

theorem index_sum (p : RP) (A : List ι) :
    (A.map (fun i => index p (derivative p * q i))).sum =
    2 * ∑ x ∈ zeros p, (A.map (fun i => sig (q i) x)).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons,List.sum_cons,ih,tarski_query]
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add,sig]

theorem count_pos (hu : q u = 1) (hv : q v = -1) (hm : ∀ i j, q (m i j) = q i * q j)
    (p : RP) (L : Tests ι) :
    0 < ((expansion u v m L).map (fun i => index p (derivative p * q i))).sum ↔
    atRoot L q p := by
  rw [index_sum]
  simp_rw [expansion_sum hu hv hm]
  constructor
  · intro h
    by_contra hn
    have hz : ∀ x ∈ zeros p, ¬ atPoint L q x := fun x hx h => hn ⟨x,hx,h⟩
    rw [Finset.sum_ite_of_false hz] at h
    simp at h
  · rintro ⟨x,hx,h⟩
    apply mul_pos (by decide)
    exact Finset.sum_pos' (fun i _ => by split <;> positivity)
      ⟨x,hx,by rw [ite_eq_left h]; positivity⟩

end Attainable.QE
end
