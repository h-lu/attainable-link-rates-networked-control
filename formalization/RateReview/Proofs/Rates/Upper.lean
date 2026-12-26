module

public import RateReview.Proofs.Rates.Recover

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Description
variable (D : Description d β fast)

variable {D} {F : D.Cuts} {t : ℕ} {a : ℕ → ℕ}
  {f : Tape d} {X : Kind} (S : Scene f)
  (he : ∀ k, S.E k)
  (hb : ∀ k, S.band k = stage F t j k (a k))
  (hx : D.target j ≤ x)

include hb hx

theorem near_fast (hf : fast = true) (m) : S.Near x m (m+2) 0 := by
  intro k hl _ i
  rw [hb,easy F t hf]
  refine ⟨?_,.inr le_rfl⟩
  change point (price F t j k (a k)) i ≤ _
  rw [price_eq]
  have h := hx i
  rw [D.simple hf] at h
  have hm := Slow.tol_down (show m+2 ≤ t+k by omega)
  rw [Slow.tol_half] at hm
  linarith [F.le (j := j) (Nat.zero_le k) (a k).unpair.1 i]

theorem near_slow (hf : fast = false) (m) : ∃ L b, S.Near x m L b := by
  choose r hr using fun i => D.tend j i (tolerance_pos (m+3))
  obtain ⟨b,hb'⟩ := (finite_range r).bddAbove
  obtain ⟨l,hl⟩ := fade (m+3)
  refine ⟨m+4+l+b,b,?_⟩
  intro k hk _ i
  rw [hb]
  have hi : r i ≤ b := hb' (mem_range_self i)
  have hm : point (price F t j k (a k)) i ≤ x i + tolerance (m+2) := by
    rw [price_eq]
    have h := Slow.tol_down (show m+4 ≤ t+k by omega)
    have h' := hr i
    rw [Slow.tol_half] at h h'
    rw [Slow.tol_half] at h
    linarith [F.le (j := j) (show r i ≤ k by omega) (a k).unpair.1 i,hx i]
  have hp := hm.trans (add_le_add le_rfl (Slow.tol_down (show m+1 ≤ m+2 by omega)))
  refine ⟨hp,?_⟩
  simp only [stage,wave,hf,Bool.false_eq_true,ite_false]
  split
  · by_cases h : row k < b
    · exact .inr h
    left; rw [point_high]
    refine max_le hp ?_
    exact (F.le (j := j) (show r i ≤ row k by omega) k i).trans
      ((hr i).le.trans (add_le_add (hx i) (Slow.tol_down (by omega))))
  split
  · rename_i hh
    left; rw [point_bump]
    have hd := (hl k (by omega) hh).trans (Nat.le_add_left _ t)
    have hu := Slow.tol_down (show m+2 ≤ t+row k by omega)
    rw [Slow.tol_half] at hu hm
    linarith
  exact .inl hp

include he in
theorem upper (hc : X = .D → Computable S.first ∧ fast = true) : Achieves X f x := by
  have hn : 0 ≤ x := fun i => (D.nonneg j i).trans (hx i)
  rcases Bool.eq_false_or_eq_true fast with hf|hf
  · exact S.rates (L := fun m => m+2) (b := fun _ => 0) hn he
      (near_fast S hb hx hf) (fun h => ⟨(hc h).1,by clear * -; fun_prop,.const _⟩)
  choose L b h using near_slow S hb hx hf
  exact S.rates hn he h (fun h => by have := (hc h).2; simp [hf] at this)

end Description

end Rates

end Attainable
end
