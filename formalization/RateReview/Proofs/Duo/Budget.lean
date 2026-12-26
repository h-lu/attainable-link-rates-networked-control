module

public import RateReview.Proofs.Queue.Recover
public import RateReview.Proofs.Merge.Graphs
public import RateReview.Proofs.Single.Reduction

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Duo
open Effective Grid Wire Design Signal Rhythm

variable {g : Net} {K U : Type} [Fintype K] [Fintype U] {p : Plant} {s : Protocol p}
    {j : Bool → Link g} {i : Fin 2} {e : Link g} {t l m n a b : ℕ} {X : Kind}
    {f : Tape 2} {B : Amount} {S A : Type} {E : Screen S} {R : Law S A E}
    {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop} {shape : Plant → Prop}

def ix (b : Bool) : Fin 2 := if b then 1 else 0
def side (i : Fin 2) := decide (i=1)
theorem ix_side (i) : ix (side i) = i := by fin_cases i <;> rfl
theorem side_ix (b) : side (ix b) = b := by cases b <;> rfl

def ask (j : Bool → Link g) (y : Rhythm.Output 2) (e : Link g) : ℕ :=
  if e = j false then Realize.alphabet 0 y else
  if e = j true then Realize.alphabet 1 y else 1

theorem bound (j : Bool → Link g) (y e) : 1 ≤ ask j y e ∧ ask j y e ≤ 2 := by
  unfold ask
  split_ifs <;> first | exact Realize.bound .. | decide

theorem at_port (hj : j false ≠ j true) (y b) :
    ask j y (j b) = Realize.alphabet (ix b) y := by
  cases b <;> simp [ask,ix,hj.symm]

def budget (j : Bool → Link g) (p : Plant) : Budget p :=
  fun e => (pairPrice (j false).val (j true).val e.val : ℝ)

theorem positive (j : Bool → Link g) (p) : 0 ≤ budget j p := by
  intro e
  change (0:ℝ) ≤ (pairPrice _ _ e.val : ℝ)
  unfold pairPrice
  split <;> norm_num

variable (w : Channel g K U 2 p)

theorem price (j : Bool → Link g) (b) :
    budget j p (w.link.symm (j b)) = 3/4 := by
  change (pairPrice _ _ (j b).val : ℝ) = _
  cases b <;> norm_num [pairPrice]

theorem window_price (ha : Attains p .reserve X s (budget j p))
    (hc : ∀ i t, charge f i t ≤ cost s (w.link.symm (j (side i))) t) :
    Achieves X f Token.three := by
  obtain ⟨N,hN,he⟩ := Realize.windows ha.1.legal ha.2.1 ha.2.2
  refine ⟨fun k => N (k+1),?_,fun h => (he h).comp Primrec.succ.to_comp⟩
  intro k i a n
  unfold Token.three
  by_cases hn : N (k+1) ≤ n
  · obtain ⟨hn',hw⟩ := hN (k+1) (Nat.succ_pos k)
    have h := hw (w.link.symm (j (side i))) a n hn
    rw [average,price,div_le_iff₀ (Nat.cast_pos.mpr (hn'.trans hn) : (0:ℝ) < n),
      mul_comm _ (n:ℝ)] at h
    have hb : blockCost (charge f i) a n ≤ blockCost (cost s (w.link.symm (j (side i)))) a n :=
      Finset.sum_le_sum fun _ _ => hc i _
    exact (hb.trans h).trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Slow.tol_down (Nat.le_succ k))) (Nat.cast_nonneg n)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  exact (charge_le f i a n).trans ((Nat.cast_le.mpr (le_of_not_ge hn)).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by norm_num)
      (tolerance_pos _).le))))
theorem window_bound (hj : j false ≠ j true)
    (hc : ∀ e t, s.clock (w.link.symm e) t = ask j (f t) e) (hb : Cap f Token.three B) :
    WindowBound s (budget j p) (Realize.limit B) := by
  intro k _
  refine ⟨Nat.succ_pos _,fun e a n hn => ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
  by_cases he : ∃ b, w.link e = j b
  · obtain ⟨b,he⟩ := he
    rw [show e = w.link.symm (j b) from (w.link.eq_symm_apply).mpr he]
    have hp (t) : cost s (w.link.symm (j b)) t = charge f (ix b) t := by
      rw [cost,hc,at_port hj,Realize.bits]; rfl
    rw [average,price,funext hp,div_le_iff₀ (Nat.cast_pos.mpr hn' : (0:ℝ) < n)]
    have h := hb (k+1) (ix b) a n
    have hl := pay (Nat.le_of_succ_le hn : B (k+1)*2^(k+1) ≤ n)
    rw [Slow.tol_half,Token.three] at h
    rw [Slow.tol_half] at hl
    linarith
  push Not at he
  have hz (t) : cost s e t = 0 := by
    have hu := hc (w.link e) t
    rw [Equiv.symm_apply_apply,ask,ite_eq_right (he _),ite_eq_right (he _)] at hu
    simp [cost,hu]
  rw [average,funext hz]
  simp only [blockCost,Finset.sum_const_zero,zero_div]
  exact add_nonneg (positive j p _) (tolerance_pos _).le

theorem attain (hj : j false ≠ j true) (hx : X ≠ .S)
    (hc : ∀ e t, s.clock (w.link.symm e) t = ask j (f t) e)
    (hs : Safe p .reserve s) (he : X = .C ∨ X = .D → Algorithmic s)
    (ha : Achieves X f Token.three) : budget j p ∈ region p .reserve X := by
  obtain ⟨B,hB,hc'⟩ := ha
  have hw := window_bound w hj hc hB
  refine ⟨s,hs,meets_of_modulus hs.legal (positive j p) hw,?_⟩
  cases X with
  | A => trivial
  | C => exact he (.inl rfl)
  | D => exact ⟨he (.inr rfl),_,Realize.c_limit (hc' rfl),hw⟩
  | S => contradiction

end Duo

end Attainable
end
