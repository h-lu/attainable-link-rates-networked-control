module

public import RateReview.Proofs.Repeat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Concatenating finite tables and exact rational time sharing (Corollary 2.5). -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable


variable {p : Plant} {τ : Row} {x y : Budget p} {m n : ℕ}

/-- Total costs of a successful nonempty table of the indicated length. -/
def TableTotal (p : Plant) (τ : Row) (n : ℕ) (x : Budget p) : Prop :=
  0 < n ∧ ∃ (s : Protocol p) (q : ℚ), Legal p s ∧ Radius τ q ∧ SafeThrough p s q n ∧
    ∀ e, blockCost (cost s e) 0 n = x e

theorem means_iff_total :
    x ∈ means p τ ↔ ∃ n : ℕ, TableTotal p τ n ((n : ℝ) • x) := by
  constructor
  · rintro ⟨s,q,n,hl,hr,hn,hs,rfl⟩
    refine ⟨n,hn,s,q,hl,hr,hs,?_⟩
    intro e
    simp only [Pi.smul_apply,smul_eq_mul,average]
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  · rintro ⟨n,hn,s,q,hl,hr,hs,he⟩
    refine ⟨s,q,n,hl,hr,hn,hs,?_⟩
    funext e
    simp only [average,he,Pi.smul_apply,smul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

theorem Radius.min {q b : ℚ} (hq : Radius τ q) (hb : Radius τ b) :
    Radius τ (min q b : ℚ) := by
  rw [Rat.cast_min]
  cases τ <;> simp_all [Radius]

theorem TableTotal.add (hp : Valid p) (hm : TableTotal p τ m x) (hn : TableTotal p τ n y) :
    TableTotal p τ (m+n) (x+y) := by
  obtain ⟨hm,s,q,hl,hr,hs,hx⟩ := hm
  obtain ⟨hn,u,b,hu,hb,ht,hy⟩ := hn
  let F := fun i : ℕ => if i < m then s else u
  let d := fun i : ℕ => if i < m then 0 else m
  have hf : ∀ i, Legal p (F i) := by intro i; unfold F; split <;> assumption
  have hd : ∀ i, d i ≤ i := by intro i; unfold d; split <;> omega
  have hmin := hr.min hb
  refine ⟨by omega,restart F d,min q b,restart_legal hf hd,hmin,?_,?_⟩
  · apply restart_safe hp (zero_le_one.trans hmin.one_le)
    intro t ht'
    by_cases h : t < m
    · refine ⟨0,t,m,s,(zero_add _).symm,h,hl,hs.mono ?_,?_⟩
      · rw [Rat.cast_min]; exact min_le_left _ _
      · intro i hi; simp [F,d,hi.trans_lt h]
    · refine ⟨m,t-m,n,u,by omega,by omega,hu,ht.mono ?_,?_⟩
      · rw [Rat.cast_min]; exact min_le_right _ _
      · intro i hi; simp [F,d]
  · intro e
    rw [blockCost_add,zero_add,Pi.add_apply,← hx,← hy]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro t ht'
      simp [cost,restart,F,d,Finset.mem_range.mp ht']
    · apply Finset.sum_congr rfl
      intro t _
      simp [cost,restart,F,d]

theorem TableTotal.copies (hp : Valid p) (hm : TableTotal p τ m x) {j : ℕ} (hj : 0 < j) :
    TableTotal p τ (j*m) ((j : ℝ) • x) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using hm
  | succ j _ ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_smul, one_smul]
    exact ih.add hp hm

theorem means_ratio (hp : Valid p) (hx : x ∈ means p τ) (hy : y ∈ means p τ)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ((u : ℝ) / (u+v)) • x + ((v : ℝ) / (u+v)) • y ∈ means p τ := by
  obtain ⟨m,hm⟩ := means_iff_total.mp hx
  obtain ⟨n,hn⟩ := means_iff_total.mp hy
  have h := (hm.copies hp (Nat.mul_pos hu hn.1)).add hp (hn.copies hp (Nat.mul_pos hv hm.1))
  apply means_iff_total.mpr
  refine ⟨u*n*m+v*m*n,?_⟩
  convert h using 1
  funext e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem means_rational_mix (hp : Valid p) (hx : x ∈ means p τ) (hy : y ∈ means p τ)
    {q : ℚ} (hq : (q : ℝ) ∈ Ioo 0 1) :
    (q : ℝ) • x + (1-(q : ℝ)) • y ∈ means p τ := by
  let u := q.num.natAbs
  have hnum : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp hq.1)
  have hu : 0 < u := Int.natAbs_pos.mpr hnum.ne'
  have he : (q : ℝ) = (u : ℝ) / q.den := by
    rw [Rat.cast_def,show (u : ℝ) = (q.num : ℝ) by
      have ht : (u : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
      exact_mod_cast ht]
  have hd := q.den_pos
  have hl : u < q.den := by
    have hh := hq.2
    rw [he, div_lt_iff₀ (by positivity : 0 < (q.den : ℝ)), one_mul] at hh
    exact_mod_cast hh
  have h := means_ratio hp hx hy hu (Nat.sub_pos_of_lt hl)
  have hadd : (u : ℝ) + ((q.den-u : ℕ) : ℝ) = q.den := by
    rw [← Nat.cast_add,Nat.add_sub_of_le hl.le]
  rw [hadd,← he,Nat.cast_sub hl.le,sub_div,div_self (by positivity : (q.den : ℝ) ≠ 0),← he] at h
  exact h

end Attainable
end
