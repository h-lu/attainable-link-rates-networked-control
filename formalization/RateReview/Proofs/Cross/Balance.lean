module

public import RateReview.Proofs.Cross.Clock

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Cross
open Effective Grid Wire Design Signal Probe

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g}
    {a b : Bool} {t i j k l m n N : ℕ} {X : Kind} {S A : Type} {E : Screen S}
    {D : Law S A E} {out : A → Token.Symbol} {T : ℕ × List ℕ → Prop}
    {shape : Plant → Prop} {r r' : Inputs g Bool}

variable {F : Pair g}

variable {K U : Type} [Fintype K] [Fintype U] {w : Channel g K U 2 p}
    {z : Time} {q q' : Pulse} {x : Token.Symbol} {y : Bill}

def Low (c : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, ∀ n : ℕ, blockCost c 0 n ≤ n*ε+b

theorem low_total {I : Type} [Fintype I] (c : I → ℕ → ℝ) (hc : ∀ i, Low (c i)) :
    Low (fun t => ∑ i, c i t) := by
  intro ε hε
  let d := Fintype.card I
  let δ := ε/((d:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  choose b hb using fun i => hc i δ hd
  refine ⟨∑ i, b i,fun n => ?_⟩
  simp only [blockCost,Finset.sum_comm (s := Finset.range n)]
  apply (Finset.sum_le_sum (fun i _ => hb i n)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hh : ((d:ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  change d*(n*δ:ℝ)+_ ≤ _
  linarith [mul_le_mul_of_nonneg_left (show (d:ℝ)*δ ≤ ε by linarith)
    (Nat.cast_nonneg (α := ℝ) n)]

def surplus (F : Pair g) (w : Channel g K U 2 p) (s : Protocol p) (t : ℕ) :=
  ∑ e : Link g, (cost s (w.link.symm e) t - Duo.budget F.port p (w.link.symm e))

theorem small (w : Channel g K U 2 p) (ha : Attains p .reserve X s (Duo.budget F.port p)) :
    Low (surplus F w s) := by
  obtain ⟨M,hM,_⟩ := Realize.windows ha.1.legal ha.2.1 ha.2.2
  apply low_total (fun e t => cost s (w.link.symm e) t - Duo.budget F.port p (w.link.symm e))
  intro e ε hε
  obtain ⟨k,hk⟩ := Ledger.tolerance_small hε
  have ht := Slow.tol_down (Nat.le_succ k)
  obtain ⟨hp,hm⟩ := hM _ (Nat.succ_pos k)
  refine ⟨M (k+1),fun n => ?_⟩
  rw [blockCost,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  let a := w.link.symm e
  change blockCost (cost s a) 0 n - n*Duo.budget F.port p a ≤ _
  by_cases h : M (k+1) ≤ n
  · have hh := hm a 0 n h
    rw [average,div_le_iff₀ (Nat.cast_pos.mpr (hp.trans h) : (0:ℝ) < n)] at hh
    linarith [mul_le_mul_of_nonneg_left (show tolerance (k+1) ≤ ε by linarith [tolerance_pos k])
      (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) (M (k+1))]
  have hn := Nat.cast_le (α := ℝ) |>.mpr (le_of_not_ge h)
  have hc : 0 ≤ Duo.budget F.port p a := ha.2.1.1 _
  linarith [blockCost_le (ha.1.legal.binary_le w.common a) 0 n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le]

theorem sparse {P : ℕ → Prop} {c d : ℕ → ℝ} (hc : Low c) (hd : ∀ i, 0 ≤ d i)
    (h : ∀ i, Queue.penalty P i / 2 + d (i+1) ≤ d i + c i) : Queue.Sparse P := by
  have hh (n) : blockCost (Queue.penalty P) 0 n / 2 + d n ≤ d 0 + blockCost c 0 n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [blockCost_add,blockCost_add c,blockCost_one,blockCost_one,zero_add]
      linarith [h n]
  intro ε hε
  obtain ⟨b,hb⟩ := hc (ε/2) (by positivity)
  exact ⟨2*(d 0+b),fun n => by linarith [hd n,hh n,hb n]⟩

end Cross

end Attainable
end
