module

public import RateReview.Proofs.QE.Branches

@[expose] public section
noncomputable section
open scoped Classical Topology
open Set Filter Polynomial SignType
namespace Attainable.QE


abbrev Info := ℕ × ℤ

def info (p : RP) : Info := (p.natDegree,(topSign p : ℤ))

def promote (a : ℤ) (s : Info) : Info := if s.2 = 0 then (0,a) else (s.1+1,s.2)

def infoC (p : UP) : Cases Info :=
  p.foldr (fun a t => bindC t fun s => bindC (signC a) fun z => out (promote z s)) (out (0,0))

def lower (s : Info) : ℤ := s.2 * (-1)^s.1

def edgeDiff (p q : Info) : ℤ := p.2 * q.2 - lower p * lower q

@[fun_prop] theorem pr_ipow : Primrec (fun t : ℤ × ℕ => t.1 ^ t.2) := by
  have h : Primrec (fun t : ℤ × ℕ => (fun a => a * t.1)^[t.2] (1 : ℤ)) := by fun_prop
  apply h.of_eq
  rintro ⟨a,n⟩
  change (fun z => z * a)^[n] 1 = a ^ n
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',pow_succ,ih]

@[fun_prop] theorem pr_promote : Primrec (fun t : ℤ × Info => promote t.1 t.2) := by
  unfold promote
  fun_prop

@[fun_prop] theorem pr_infoC : Primrec infoC := by
  unfold infoC
  fun_prop

@[fun_prop] theorem pr_lower : Primrec lower := by
  unfold lower
  fun_prop

@[fun_prop] theorem pr_edgeDiff : Primrec (fun t : Info × Info => edgeDiff t.1 t.2) := by
  unfold edgeDiff
  fun_prop


theorem int_sign_zero (a : ℝ) : (sign a : ℤ) = 0 ↔ a = 0 := by
  conv_rhs => rw [← sign_eq_zero_iff]
  rcases (sign a).trichotomy with h | h | h <;> rw [h] <;> decide

@[simp] theorem info_zero (p : RP) : (info p).2 = 0 ↔ p = 0 := by
  simp [info,topSign,int_sign_zero]

theorem info_degree (p : RP) : (info p).1 = p.natDegree := rfl

theorem info_lower (p : RP) : lower (info p) = (botSign p : ℤ) := by
  simp [lower,info,topSign,botSign,coe_pow]

theorem info_boundary (p q : RP) : edgeDiff (info p) (info q) = boundary p q := by
  rw [edgeDiff,info_lower,info_lower]; rfl

theorem info_cons (a : ℝ) (p : RP) : info (C a + X*p) = promote (sign a) (info p) := by
  unfold promote
  by_cases hp : p = 0
  · simp [hp,info,topSign]
  rw [ite_eq_right (mt (info_zero p).mp hp)]
  have he : (C a + X*p).leadingCoeff = p.leadingCoeff := by
    rw [← coeff_natDegree,natDegree_C_add,natDegree_X_mul hp,coeff_add,coeff_C,
      ite_eq_right (Nat.succ_ne_zero _),zero_add,coeff_X_mul,coeff_natDegree]
  simp [info,topSign,natDegree_C_add,natDegree_X_mul hp,he]

theorem runs_info (x : List ℝ) (p : UP) : Runs x (infoC p) (info (readU x p)) := by
  induction p with
  | nil =>
    rw [read_nil,show info 0 = (0,0) by simp [info,topSign]]
    exact runs_out _ _
  | cons a p ih =>
    rw [read_cons,info_cons]
    unfold infoC at *
    rw [List.foldr_cons]
    apply ih.bind
    apply (runs_sign x a).bind
    exact runs_out _ _

end Attainable.QE
end
