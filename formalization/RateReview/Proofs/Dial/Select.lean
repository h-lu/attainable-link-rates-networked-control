module

public import RateReview.Proofs.Dial.Numbers

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Dial
open Effective QE Grid


abbrev Quote := Fraction × Fraction × Fraction

def Works (P : ℕ) (T : ℚ) (j : ℕ) (q : Quote) : Prop :=
  let r := width P j
  let x := (rat q.1 : ℝ)
  top P - (r+r+r) < level P q.2.1 ∧ level P q.2.1 < x ∧
    T - top P + (r+r) < level P q.2.2 ∧ level P q.2.2 < T - x

variable {P : ℕ} {T : ℚ}

theorem pr_works (hP : 2 ≤ P) (T : ℚ) :
    PrimrecPred fun z : ℕ × Quote => Works P T z.1 z.2 := by
  have ha := Presented.high (Z := ℕ × Quote) (by omega : 1 ≤ P)
  have hr := Presented.radius (Z := ℕ × Quote) hP _ .fst
  have ht := Presented.rational (Z := ℕ × Quote) T
  have hx := Presented.code (Z := ℕ × Quote) _ (.comp .fst .snd)
  have hd := Presented.mean (Z := ℕ × Quote) hP (fun z => z.2.2.1) (by fun_prop)
  have ho := Presented.mean (Z := ℕ × Quote) hP (fun z => z.2.2.2) (by fun_prop)
  exact ((ha.sub ((hr.add hr).add hr)).lt hd).and <| (hd.lt hx).and <|
    (((ht.sub ha).add (hr.add hr)).lt ho).and (ho.lt (ht.sub hx))

theorem interval (hP : 2 ≤ P) {x y : ℝ} (h : x < y) :
    ∃ q, x < level P q ∧ level P q < y := by
  have hg := separation hP
  obtain ⟨q,h₁,h₂⟩ := fraction_between
    (div_lt_div_of_pos_right (sub_lt_sub_right h (bottom P)) hg)
  exact ⟨q,by unfold level; linarith [(div_lt_iff₀ hg).mp h₁],
    by unfold level; linarith [(lt_div_iff₀ hg).mp h₂]⟩

theorem width_pos (hP : 2 ≤ P) (j) : 0 < width P j :=
  mul_pos (tolerance_pos _) (separation hP)

theorem works_exists (hP : 2 ≤ P) (T : ℚ) (j) : ∃ q, Works P T j q := by
  let r := width P j
  have h : 0 < r := width_pos hP _
  obtain ⟨x,h₁,h₂⟩ := fraction_between (show top P - (r+r+r) < top P - (r+r) by linarith)
  obtain ⟨d,hd,hd'⟩ := interval hP h₁
  obtain ⟨o,ho,ho'⟩ := interval hP (show T-top P+(r+r) < T-(rat x:ℝ) by linarith)
  exact ⟨(x,d,o),hd,hd',ho,ho'⟩

structure Prices (P : ℕ) where
  high : 2 ≤ P
  T : ℚ
  low : top P + bottom P + gap P / 4 < T
  upper : (T : ℝ) < top P + bottom P + gap P / 2
  q : ℕ → Quote
  c_q : Computable q
  works : ∀ j, Works P T j (q j)

theorem c_choice {X Z : Type} [Primcodable X] [Denumerable Z] {R : X → Z → Prop}
    (hr : ComputablePred (fun z : X × Z => R z.1 z.2)) (h : ∀ x, ∃ z, R x z) :
    ∃ g, Computable g ∧ ∀ x, R x (g x) := by
  have he (x) : ∃ i, R x (Denumerable.ofNat Z i) := by
    obtain ⟨z,hz⟩ := h x
    exact ⟨Encodable.encode z,by rw [Denumerable.ofNat_encode]; exact hz⟩
  obtain ⟨g,hg,hg'⟩ := c_search (P := fun x i => R x (Denumerable.ofNat Z i))
    (preimage hr (.pair .fst ((Computable.ofNat Z).comp .snd))) he
  exact ⟨_,(Computable.ofNat Z).comp hg,hg'⟩

theorem prices_exist (hP : 2 ≤ P) : Nonempty (Prices P) := by
  obtain ⟨T,h₁,h₂⟩ := exists_rat_btwn (show top P + bottom P + gap P / 4 <
      top P + bottom P + gap P / 2 by linarith [separation hP])
  obtain ⟨g,hg,he⟩ := c_choice (R := Works P T)
    (pr_works hP T).computablePred (works_exists hP T)
  exact ⟨hP,T,h₁,h₂,g,hg,he⟩

end Dial

end Attainable
end
