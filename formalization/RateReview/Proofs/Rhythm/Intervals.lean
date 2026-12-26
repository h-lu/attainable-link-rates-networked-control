module

public import RateReview.Proofs.Rhythm.Scene

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rhythm
open Effective QE Grid Necessity Reel

variable {d : ℕ} {i : Fin d} {k m t n a : ℕ} {q : RatVec d}

variable {x : Vec d} {f : Tape d} {B : Amount} {X : Kind}

namespace Scene
variable (S : Scene f)

theorem final_upper (hx : 0 ≤ x) (hk : S.E k) (hh : ¬ S.E (k+1))
    (hl : point (S.band k).1 ≤ x) : Achieves X f x := by
  refine ⟨_,Cap.paste (m := S.first k) (B := fun _ => (S.band k).2.2+2) hx ?_,
    fun _ => .const _⟩
  intro m i a n ha
  rw [S.on_page ⟨hk,ha,fun h => (hh h).elim⟩]
  have hu := upper_price (S.good k hk) i (a-S.first k) n
    ((hl i).trans (le_add_of_nonneg_right (tolerance_pos m).le))
    (Nat.cast_nonneg (α := ℝ) (S.band k).2.2) (.inr le_rfl)
  push_cast; linarith

def Near (x : Vec d) (m L b : ℕ) :=
  ∀ k ≥ L, S.E k → ∀ i, point (S.band k).1 i ≤ x i + tolerance (m+1) ∧
    (point (S.band k).2.1 i ≤ x i + tolerance (m+1) ∨ (S.band k).2.2 ≤ b)

variable {L b : ℕ}

theorem small (h : S.Near x m L b) (hl : L ≤ k) (hw : S.Window k a n) (i) :
    blockCost (charge f i) a n ≤ n*(x i+tolerance (m+1)) + (b+2:ℕ) := by
  rw [S.on_page hw]
  have hh := h k hl hw.1 i
  have hr := upper_price (S.good k hw.1) i (a-S.first k) n hh.1
    (Nat.cast_nonneg (α := ℝ) b) (hh.2.imp_right (fun hh => Nat.cast_le.mpr hh))
  push_cast; linarith

theorem from_page (h : S.Near x m L b) (hl : L ≤ k) (hk : S.E k)
    (hb : (b+2)*2^(m+1) ≤ k) (i n) :
    blockCost (charge f i) (S.first k) n ≤ n*(x i+tolerance m)+(b+2:ℕ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hh : S.E (k+1) → S.first k+n ≤ S.first (k+1)
    · have hh' := S.small h hl (n := n) ⟨hk,le_rfl,hh⟩ i
      exact hh'.trans (by gcongr; exact Slow.tol_down (by omega))
    push Not at hh
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (S.up (show k < k+1 by omega)).le
    have hb' : (b+2)*2^(m+1) ≤ r := by have := S.space k hh.1; omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
    have hl' := ih l (by have := S.space k hh.1; omega) (k := k+1) (by omega) hh.1 (by omega)
    have hh' := S.small h hl (n := r) ⟨hk,le_rfl,fun _ => hr.ge⟩ i
    rw [blockCost_add,← hr,Nat.cast_add]
    have he := pay hb'
    rw [Slow.tol_half] at hh' he
    linarith

theorem after (h : S.Near x m L b) (he : ∀ i, S.E i)
    (ha : S.first (L+(b+2)*2^(m+1)) ≤ a) (i n) :
    blockCost (charge f i) a n ≤ n*(x i+tolerance m)+(2*(b+2):ℕ) := by
  have hex : ∃ k, a < S.first k := ⟨a+1,S.up.id_le _⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h₀
    have := Nat.find_spec hex
    rw [h₀] at this
    exact this.not_ge ((S.up.monotone (Nat.zero_le _)).trans ha))
  rw [Nat.succ_eq_add_one] at hk
  have ht := not_lt.mp (Nat.find_min hex (show k < Nat.find hex by omega))
  have ht' := Nat.find_spec hex
  rw [hk] at ht'
  have hl := S.up.lt_iff_lt.mp (ha.trans_lt ht')
  by_cases hh : a+n ≤ S.first (k+1)
  · have hh' := S.small h (k := k) (by omega) (n := n) ⟨he _,ht,fun _ => hh⟩ i
    exact hh'.trans (by gcongr; exact Slow.tol_down (by omega); omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht'.le
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
  have hr' := S.small h (k := k) (by omega) (n := r) ⟨he _,ht,fun _ => hr.ge⟩ i
  have hs := S.from_page h (k := k+1) (by omega) (he _) (by omega) i l
  rw [blockCost_add,← hr,Nat.cast_add]
  have hh' := mul_le_mul_of_nonneg_left (Slow.tol_down (Nat.le_succ m)) (Nat.cast_nonneg (α := ℝ) r)
  push_cast at *; linarith

end Scene

end Rhythm

end Attainable
end
