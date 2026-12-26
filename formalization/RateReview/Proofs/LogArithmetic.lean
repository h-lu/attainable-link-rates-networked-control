module

public import RateReview.Proofs.LogCodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Effective comparisons of logarithmic expressions by positive integer powers.
No numerical approximation or decision oracle for real equality is used. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective

theorem pr_pow : Primrec₂ (fun n m : ℕ => n ^ m) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem pr_sign : Primrec Equiv.intEquivNatSumNat := by
  apply Primrec.encode_iff.mp
  exact (Primrec.encode (α := ℤ)).of_eq fun z => by cases z <;> rfl

theorem pr_pos : Primrec Int.toNat := by
  have h := Primrec.sumCasesOn pr_sign (g := fun _ n => n) (h := fun _ _ => 0)
    Primrec.snd (Primrec.const 0).to₂
  exact h.of_eq fun z => by cases z <;> rfl

theorem pr_neg : Primrec (fun z : ℤ => (-z).toNat) := by
  have h := Primrec.sumCasesOn pr_sign (g := fun _ _ => 0) (h := fun _ n => n+1)
    (Primrec.const 0).to₂ (Primrec.succ.comp .snd).to₂
  apply h.of_eq
  rintro (_ | n)
  · change 0 = (-((Int.ofNat _) : ℤ)).toNat
    simp
  · rfl

/-- A triple (a,b,k) certifies k x = log₂ a − log₂ b. -/
abbrev Powers := ℕ × ℕ × ℕ

def Represents (v : Powers) (x : ℝ) : Prop :=
  0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
    (v.2.2 : ℝ) * x = Real.logb 2 v.1 - Real.logb 2 v.2.1

def plus (u v : Powers) : Powers :=
  (u.1 ^ v.2.2 * v.1 ^ u.2.2, u.2.1 ^ v.2.2 * v.2.1 ^ u.2.2, u.2.2 * v.2.2)

def minus (v : Powers) : Powers := (v.2.1,v.1,v.2.2)

def scale (q : Fraction) (v : Powers) : Powers :=
  (v.1 ^ q.1.toNat * v.2.1 ^ (-q.1).toNat,
   v.2.1 ^ q.1.toNat * v.1 ^ (-q.1).toNat, (q.2 + 1) * v.2.2)

def term (t : Fraction × ℕ) : Powers := scale t.1 (t.2+1,1,1)

def powers (l : LogCode) : Powers := l.foldr (fun t v => plus (term t) v) (1,1,1)

def fraction (q : Fraction) : Powers := scale q (2,1,1)

def entry (b : LogCode) (v : BaseEntry) : Powers := plus (scale v.1 (powers b)) (powers v.2)

variable {u v : Powers} {x y : ℝ}

theorem Represents.log {n : ℕ} (hn : 0 < n) :
    Represents (n,1,1) (Real.logb 2 (n : ℝ)) := by
  simp [Represents,hn,Real.logb_one]

theorem Represents.zero : Represents (1,1,1) 0 := by simp [Represents]

theorem Represents.plus (hu : Represents u x) (hv : Represents v y) :
    Represents (Effective.plus u v) (x+y) := by
  obtain ⟨ha,hb,hk,he⟩ := hu
  obtain ⟨hc,hd,hl,hf⟩ := hv
  simp only [Represents,Effective.plus]
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity)]
  simp only [Real.logb_pow]
  linear_combination (v.2.2 : ℝ) * he + (u.2.2 : ℝ) * hf

theorem Represents.minus (hv : Represents v y) :
    Represents (Effective.minus v) (-y) := by
  exact ⟨hv.2.1,hv.1,hv.2.2.1,by simp [Effective.minus,hv.2.2.2]⟩

theorem Represents.scale (q : Fraction) (hu : Represents u x) :
    Represents (Effective.scale q u) ((rat q : ℝ)*x) := by
  obtain ⟨ha,hb,hk,he⟩ := hu
  simp only [Represents,Effective.scale]
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  have hz : ((q.1.toNat : ℕ) : ℝ) - ((-q.1).toNat : ℝ) = (q.1 : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg _
  unfold rat
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity)]
  simp only [Real.logb_pow]
  calc
    _ = (q.1 : ℝ) * (u.2.2 * x) := by field_simp
    _ = _ := by rw [he,← hz]; ring

theorem Represents.powers (l : LogCode) : Represents (Effective.powers l) (logValue l) := by
  induction l with
  | nil => exact Represents.zero
  | cons t l ih =>
    have h := (Represents.log (Nat.succ_pos t.2)).scale t.1
    rw [Nat.cast_succ] at h
    exact h.plus ih

theorem Represents.fraction (q : Fraction) : Represents (Effective.fraction q) (rat q : ℝ) := by
  have hlog : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  simpa only [Effective.fraction,Nat.cast_ofNat,hlog,mul_one] using
    (Represents.log (by decide : 0 < 2)).scale q

theorem Represents.entry (b : LogCode) (a : BaseEntry) :
    Represents (Effective.entry b a) (Burst.value (logValue b) a) :=
  ((Represents.powers b).scale a.1).plus (Represents.powers a.2)

theorem Represents.nonpos (hu : Represents u x) : x ≤ 0 ↔ u.1 ≤ u.2.1 := by
  obtain ⟨ha,hb,hk,he⟩ := hu
  have hk' : 0 < (u.2.2 : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hk',mul_zero,he,sub_nonpos,
    Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
  exact Nat.cast_le

def compare (u v : Powers) : Prop := (plus u (minus v)).1 ≤ (plus u (minus v)).2.1

theorem Represents.le (hu : Represents u x) (hv : Represents v y) :
    compare u v ↔ x ≤ y := by
  rw [← sub_nonpos,sub_eq_add_neg]
  exact (hu.plus hv.minus).nonpos.symm

end Effective

end Attainable
end
