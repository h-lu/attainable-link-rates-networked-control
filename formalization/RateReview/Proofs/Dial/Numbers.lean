module

public import RateReview.Proofs.Script.Install

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


def top (P : ℕ) := Real.logb 2 (P:ℝ)
def bottom (P : ℕ) := top (P-1)
def width (P j : ℕ) := tolerance (j+6)*gap P
def level (P : ℕ) (x : Fraction) := bottom P + (rat x : ℝ)*gap P

theorem separation {P : ℕ} (hP : 2 ≤ P) : 0 < gap P := by
  have h : 0 < P-1 := by omega
  apply sub_pos.mpr
  rw [Real.logb,Real.logb]
  exact div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr h) (Nat.cast_lt.mpr
    (by omega))) (Real.log_pos (by norm_num))

theorem nonneg {P : ℕ} (hP : 2 ≤ P) : 0 ≤ bottom P := by
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ P-1 by omega))

theorem gap_eq (P) : gap P = top P - bottom P := rfl

variable {Z : Type} [Primcodable Z] {f g : Z → ℝ}

def Presented (f : Z → ℝ) := ∃ c : Z → LogCode, Primrec c ∧ ∀ z, logValue (c z) = f z

namespace Presented

theorem code (a : Z → Fraction) (ha : Primrec a) : Presented (fun z => (rat (a z) : ℝ)) :=
  ⟨_,pr_oneLog.comp ha,fun _ => oneLog_val _⟩

theorem rational (q : ℚ) : Presented (fun _ : Z => (q:ℝ)) := by
  obtain ⟨a,rfl⟩ := rat_fraction q
  exact code _ (.const _)

theorem add (hf : Presented f) (hg : Presented g) : Presented (fun z => f z+g z) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨_,PR.append.comp (ha.pair hb),fun z => by rw [Burst.log_append,he,hb']⟩

theorem scale (a : Z → Fraction) (ha : Primrec a) (hf : Presented f) :
    Presented (fun z => (rat (a z) : ℝ)*f z) := by
  obtain ⟨b,hb,he⟩ := hf
  exact ⟨_,pr_scaleLog.comp (ha.pair hb),fun z => by rw [scaleLog_val,he]⟩

theorem sub (hf : Presented f) (hg : Presented g) : Presented (fun z => f z-g z) := by
  simpa [rat,sub_eq_add_neg] using hf.add (scale (fun _ => (-1,0)) (.const _) hg)

theorem lt (hf : Presented f) (hg : Presented g) : PrimrecPred fun z => f z < g z := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact (pr_under.comp (hb.pair ha)).not.of_eq (fun z => by simp [under,he,hb'])

theorem high {P : ℕ} (h : 1 ≤ P) : Presented (fun _ : Z => top P) := by
  exact ⟨_,Primrec.const (expense [P]),fun _ => by
    simpa [top,expense] using expense_succ [] h⟩

theorem low {P : ℕ} (h : 2 ≤ P) : Presented (fun _ : Z => bottom P) :=
  high (by omega : 1 ≤ P-1)
theorem diff {P : ℕ} (h : 2 ≤ P) : Presented (fun _ : Z => gap P) :=
  (high (by omega : 1 ≤ P)).sub (low h)
theorem radius {P : ℕ} (h : 2 ≤ P) (j : Z → ℕ) (hj : Primrec j) :
    Presented (fun z => width P (j z)) := by
  simpa [width] using scale (fun z => epsF (j z+6)) (by fun_prop) (diff h)
theorem mean {P : ℕ} (h : 2 ≤ P) (a : Z → Fraction) (ha : Primrec a) :
    Presented (fun z => level P (a z)) := (low h).add (scale a ha (diff h))

end Presented

end Dial

end Attainable
end
