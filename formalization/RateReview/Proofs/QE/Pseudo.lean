module

public import RateReview.Proofs.QE.Leading

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


/-- One leading term cancellation with a positive multiplier. -/
def cancelU (z : UP × UP × ℕ × ℕ) : UP :=
  let p := z.1
  let q := z.2.1
  let a := p.getD z.2.2.1 []
  let b := q.getD z.2.2.2 []
  addU (scaleU (mulS a a) q)
    (negU (scaleU (mulS a b) (shiftU (z.2.2.2 - z.2.2.1) p)))

@[fun_prop] theorem pr_cancelU : Primrec cancelU := by unfold cancelU; fun_prop

def cancelP (p q : RP) : RP :=
  C (p.leadingCoeff*p.leadingCoeff)*q -
    C (p.leadingCoeff*q.leadingCoeff)*(X^(q.natDegree-p.natDegree)*p)

theorem read_cancel (x : List ℝ) (p q : UP) :
    readU x (cancelU (p,q,(readU x p).natDegree,(readU x q).natDegree)) =
      cancelP (readU x p) (readU x q) := by
  simp only [cancelU,read_add,read_neg,read_scale,read_shift,val_mul,← read_coeff,coeff_natDegree,
    cancelP,sub_eq_add_neg]

theorem index_cancel {p : RP} (hp : p ≠ 0) (q : RP) :
    index p (cancelP p q) = index p q := by
  unfold cancelP
  rw [← mul_assoc _ _ p]
  exact index_reduce _ _ _ (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hp))

theorem degree_cancel {p q : RP} (hp : p ≠ 0) (hq : q ≠ 0) (hd : p.natDegree ≤ q.natDegree)
    (hn : cancelP p q ≠ 0) : (cancelP p q).natDegree < q.natDegree := by
  let a := C (p.leadingCoeff*p.leadingCoeff)*q
  let b := C (p.leadingCoeff*q.leadingCoeff)*(X^(q.natDegree-p.natDegree)*p)
  have ha := leadingCoeff_ne_zero.mpr hp
  have hb := leadingCoeff_ne_zero.mpr hq
  have h₁ : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero ha ha)) hq
  have h₂ : b ≠ 0 := mul_ne_zero (C_ne_zero.mpr (mul_ne_zero ha hb))
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp)
  have da : a.natDegree = q.natDegree := natDegree_C_mul (mul_ne_zero ha ha)
  have db : b.natDegree = q.natDegree := by
    unfold b
    rw [natDegree_C_mul (mul_ne_zero ha hb),natDegree_X_pow_mul _ hp]
    omega
  have hlc : a.leadingCoeff = b.leadingCoeff := by
    simp [a,b,leadingCoeff_mul]
    ring
  have he : a.degree = b.degree := by
    rw [degree_eq_natDegree h₁,degree_eq_natDegree h₂,da,db]
  have ht := degree_sub_lt_left he h₁ hlc
  rw [degree_eq_natDegree h₁,da] at ht
  exact (natDegree_lt_iff_degree_lt hn).mpr ht

end Attainable.QE
end
