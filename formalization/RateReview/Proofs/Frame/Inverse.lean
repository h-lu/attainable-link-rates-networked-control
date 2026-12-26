module

public import RateReview.Proofs.Frame.Scale

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {A : Type}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}

open Rhythm

variable {d : ℕ} {β : ℚ} {x' : Vec d} {B : Amount} {X : Kind} {i' : Fin d}
  {o : A → Rhythm.Output d}


namespace Space

variable (S : Space C β)
include S

theorem half_price (r : ℝ) (k : ℕ) :
    paid C r + tolerance (k+1) ≤ paid C (r+tolerance k) := by
  rw [paid_add,Slow.tol_half]
  apply add_le_add_right
  rw [le_div_iff₀ (Nat.cast_pos.mpr C.pos : (0:ℝ)<C.span),Clock.span,Nat.cast_add]
  have he : (C.extra:ℝ) ≤ C.width := Nat.cast_le.mpr S.half
  linarith [mul_le_mul_of_nonneg_left he (tolerance_pos k).le]

variable (hx : x' ∈ subpeak d β) (hz : Valid z) (hb : Cap (bill o z) (scaled C x') B)
include hx hz hb

theorem infinite (i : Fin d) : Live z := by
  have hh := hx i
  apply live (unit o i) (r := x' i + tolerance S.k)
    ⟨add_nonneg hh.1 (tolerance_pos _).le,by linarith [S.small]⟩
    (S.prepaid.mono (by linarith)) _ (v := scaled C x' i + tolerance (S.k+1+1))
    _ (hb (S.k+1+1) i)
  · exact hz
  · rw [scaled,Slow.tol_half]
    linarith [S.half_price (x' i) S.k,tolerance_pos (S.k+1)]

omit hx hz hb S in
def debt (T : Space C β) (B : Amount) (k : ℕ) := ceiling C+B (T.k+k+1)

theorem inverse (hl : Live z) (he : Emits z u) : Cap (tape o u) x' (S.debt B) := by
  intro k i t n
  have hh := hx i
  have h0 := tolerance_pos (S.k+k)
  have hs := Slow.tol_down (Nat.le_add_right S.k k)
  have hf := S.prepaid.mono (show x' i + tolerance (S.k+k) ≤ (β:ℝ)+tolerance S.k by linarith)
  have h1 (t n) : blockCost (fee (price o i) z) t n ≤
      n*paid C (x' i+tolerance (S.k+k)) + B (S.k+k+1) :=
    (hb _ i t n).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (S.half_price (x' i) (S.k+k)) (Nat.cast_nonneg n)) _)
  exact (cap (unit o i) ⟨by linarith,by linarith [S.small]⟩ hf hz hl he h1 t n).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right
      (Slow.tol_down (Nat.le_add_left ..)) _) (Nat.cast_nonneg _)) _)

end Space

theorem low (S : Space C β) (hd : 0 < d) (hx : x' ∈ subpeak d β)
    (hz : Valid z) (ha : Achieves X (bill o z) (scaled C x')) :
    Live z ∧ ∃ u, Emits z u ∧ Achieves X (tape o u) x' := by
  obtain ⟨B,hb,hc⟩ := ha
  have hl := S.infinite hx hz hb ⟨0,hd⟩
  obtain ⟨u,he⟩ := emits_of hl
  refine ⟨hl,u,he,_,S.inverse hx hz hb hl he,fun h => ?_⟩
  exact PR.nadd.to_comp.comp ((Computable.const _).pair ((hc h).comp
    (Primrec.succ.to_comp.comp (PR.nadd.to_comp.comp ((Computable.const S.k).pair .id)))))

end Frame

end Attainable
end
