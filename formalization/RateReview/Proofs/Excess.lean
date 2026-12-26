module

public import RateReview.Proofs.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common finite burst allowance supplies a primitive recursive window modulus.
The chosen integer constant may depend on the witness. It needs no oracle for the budget. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

variable {p : Plant} {s : Protocol p} {R : Budget p} {B : ℝ}

theorem primrec_two_pow : Primrec (fun k : ℕ => 2 ^ k : ℕ → ℕ) := by
  have hr : Primrec (fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v*2) k) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp .snd (.const 2))
  apply hr.of_eq
  intro k
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ] using congrArg (· * 2) ih

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

theorem Bucket.bound (hb : Bucket s R B) {m : ℕ} (hm : 0 < m) (hB : B ≤ m) :
    WindowBound s R (fun k => m * 2 ^ k) := by
  intro k _
  have hp : 0 < m * 2 ^ k := by positivity
  refine ⟨hp, ?_⟩
  intro e a n hn
  have hn' : 0 < n := hp.trans_le hn
  have hn'' : (m : ℝ) * 2 ^ k ≤ n := by exact_mod_cast hn
  have he : B ≤ (n : ℝ) * tolerance k := by
    apply hB.trans
    unfold tolerance
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr hn''
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
  linarith [hb e a n hn']

theorem Bucket.primitive_modulus (hb : Bucket s R B) :
    ∃ N : ℕ → ℕ, Primrec N ∧ WindowBound s R N := by
  obtain ⟨m,hm⟩ := exists_nat_gt B
  exact ⟨_, Primrec.nat_mul.comp (.const (m+1)) primrec_two_pow,
    hb.bound (Nat.succ_pos m) (hm.le.trans (by simp))⟩

theorem Bucket.meets (hb : Bucket s R B) (hl : Legal p s) (hr : 0 ≤ R) : Meets s R :=
  ⟨hr, fun e => longRate_le_of_excess (hl.cost_nonneg e) (hl.cost_le e) (hb e)⟩

theorem Bucket.computable_kind (hb : Bucket s R B) (ha : Algorithmic s) :
    OfKind .D s R := by
  obtain ⟨N,hN,h⟩ := hb.primitive_modulus
  exact ⟨ha,N,hN.to_comp,h⟩

/-- The C = D clause of Theorem F for fixed or existential finite excess. -/
theorem same_computable : SameComputable := by
  intro p _ _ _ τ b
  ext R
  constructor
  · rintro ⟨s,B,hB,⟨hs,hm,ha⟩,hb⟩
    exact ⟨s,B,hB,⟨hs,hm,hb.computable_kind ha⟩,hb⟩
  · rintro ⟨s,B,hB,⟨hs,hm,ha⟩,hb⟩
    exact ⟨s,B,hB,⟨hs,hm,ha.1⟩,hb⟩

end Attainable
end
