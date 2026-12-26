module

public import RateReview.Proofs.Speed.Digits

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2


open Polynomial

theorem damped (k : ℕ) :
    ∃ c : ℕ, ∀ m : ℕ, ((m+1:ℕ):ℝ)^k * tolerance m ≤ c := by
  obtain ⟨r,hr⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ) < 2)).bddAbove_range
  obtain ⟨c,hc⟩ := exists_nat_gt (2*r)
  refine ⟨c,fun m => ?_⟩
  have hx : ((m+1:ℕ):ℝ)^k / 2^(m+1) ≤ r := hr (mem_range_self _)
  rw [pow_succ,← div_div] at hx
  unfold tolerance
  rw [← mul_div_assoc,mul_one]
  linarith

theorem paid (p : Polynomial ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ (l m : ℕ), ((p.eval (l+m) : ℕ) : ℝ)*tolerance m ≤ f l := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf,h⟩ := hp
    obtain ⟨g,hg,h'⟩ := hq
    refine ⟨fun l => f l + g l,by fun_prop,fun l m => ?_⟩
    rw [eval_add,Nat.cast_add,Nat.cast_add,add_mul]
    exact add_le_add (h l m) (h' l m)
  | monomial k a =>
    obtain ⟨c,hc⟩ := damped k
    refine ⟨fun l => a * (l+1)^k * c,by fun_prop,fun l m => ?_⟩
    rw [eval_monomial]
    have h : a*(l+m)^k ≤ a*((l+1)^k*(m+1)^k) := by
      rw [← mul_pow]
      gcongr
      nlinarith
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
      (tolerance_pos _).le)
    simp only [Nat.cast_mul,Nat.cast_pow]
    rw [← mul_assoc,mul_assoc _ _ (tolerance _)]
    exact mul_le_mul_of_nonneg_left (hc m) (by positivity)

namespace Device
variable (D : Device)

theorem allowance (p : Polynomial ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ l m, (D.time l m (p.eval (l+m)) : ℝ)*tolerance m ≤ f l := by
  let b := X+p*C D.bound
  let q := X+1+1 + p*(b+1) + (X+C 2*b+C 4)
  obtain ⟨f,hf,h⟩ := paid q
  refine ⟨f,hf,fun l m => ?_⟩
  apply le_trans _ (h l m)
  apply mul_le_mul_of_nonneg_right _ (tolerance_pos _).le
  apply Nat.cast_le.mpr
  simp only [time,q,b,eval_add,eval_X,eval_one,eval_mul,eval_C]
  omega

theorem invalid {p : Polynomial ℕ} {l : List Letter} {r : ℕ → ℚ}
    (he : ∀ m, ∃ t ≤ p.eval (l.length+m),
      D.run (l++List.replicate m none) t = some (D.last (rationalWord (r m)))) :
    (∀ t, ¬D.reader.Solves (D.code l) t) ↔ ∀ m, ¬yes (r m) m := by
  constructor
  · intro h m hy
    obtain ⟨t,ht,hr⟩ := he m
    rw [def_word] at hr
    obtain ⟨s,_,hs⟩ := D.witness hy.1 hy.2 hr ht
    exact h s hs
  intro h t ht
  obtain ⟨m,s,u,v,hu,hv,w,hw,h₁⟩ := D.extract ht
  obtain ⟨_,_,hr⟩ := he m
  have hh := List.map_injective_iff.mpr D.output.symm.injective
    ((D.agrees hw hr).symm.trans h₁)
  rw [def_word] at hh
  obtain ⟨rfl,rfl⟩ := split_rational hh
  exact h m ⟨hu,hv⟩

end Device

end Speed

end Attainable
end
