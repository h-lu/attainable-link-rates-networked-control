module

public import RateReview.Proofs.Offerings.Halfspaces

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offerings
open Effective Grid Scroll Rhythm Gauge Speed Offer Ledger License Rates

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j k n m : ℕ} {U : Set (Vec d)} {s en : Bool} {D E : RangeData d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
    {R T : Menu d} {a : ℕ → ℕ} {e : ℕ → Deal d} {f : Tape d} {B : Amount}

structure Support (h β : ℚ) (K : Set (Vec d)) (internal : Bool) (P : Meter J C) where
  code : RatVec d → ℕ
  fee : RatVec d → ℕ
  cc : Computable code
  cf : Computable fee
  complete : ∀ q, point q ∈ box d h → point q ∈ K → ∀ t, P.SafeFor (code q) t
  valid : ∀ q, point q ∈ box d h → (internal = true → point q ∈ K) →
    ∀ n : ℕ, 0 < n → P.SafeFor (code q) (n-1) →
    ∃ z ∈ K, ∀ i, n*z i ≤ n*point q i + fee q * (1-(β:ℝ))

def trivialMeter : Meter Unit Unit where
  V _ := 0
  M _ _ _ := 0
  w := ⟨fun _ => 0,fun _ => le_rfl,by norm_num⟩
  bounded _ := by norm_num
  mono _ _ _ := le_rfl
  rows _ _ := by norm_num

def basic (d : ℕ) (h β : ℚ) (K : Set (Vec d)) : Support h β K true trivialMeter where
  code _ := 0
  fee _ := 0
  cc := .const _
  cf := .const _
  complete _ _ _ _ _ _ := by simp [trivialMeter,Storage.Row.act,Score.dot]
  valid _ _ hu _ _ _ := ⟨_,hu rfl,by simp⟩

theorem dist_bound (H : Data h β s D) (hn : D.K.Nonempty) (hx : x ∈ box d h) :
    Metric.infDist x D.K ≤ 1 := by
  apply (Metric.infDist_le_dist_of_mem (generated_top H.generated hn)).trans
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  change -1 ≤ x i - β ∧ x i - β ≤ 1
  constructor <;> linarith [(hx i).1,H.location hx i,H.small]

theorem shadow (H : Data h β s D) (hn : D.K.Nonempty) (x : Vec d) :
    ∃ z ∈ D.K, ∀ i, z i ≤ x i + Metric.infDist x D.K := by
  obtain ⟨z,hz,he⟩ := H.core.1.exists_infDist_eq_dist hn x
  refine ⟨z,hz,fun i => ?_⟩
  have hh := dist_le_pi_dist x z i
  rw [Real.dist_eq,← he,abs_le] at hh
  linarith [hh.1]

theorem fee_exists (hb : (β:ℝ) < 1) : ∃ r : ℕ, 1 ≤ r * (1-(β:ℝ)) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / (1-(β:ℝ)))
  exact ⟨r,((div_lt_iff₀ (sub_pos.mpr hb)).mp hr).le⟩

theorem external (H : Data h β s D) (hn : D.K.Nonempty) (Q : Detector h D.K) :
    Nonempty (Support h β D.K false Q.meter) := by
  obtain ⟨r,hr⟩ := fee_exists H.small
  have hf : Computable fun q => (Q.bill q + 1)*r :=
    PR.nmul.to_comp.comp ((Primrec.succ.to_comp.comp Q.c_bill).pair (.const r))
  refine ⟨⟨Q.name,_,Q.c_name,hf,Q.accepts,?_⟩⟩
  intro q hq _ n hn' hp
  have hd := dist_bound H hn hq
  have hh := Q.covers q hq hd _ hp
  obtain ⟨z,hz,he⟩ := shadow H hn (point q)
  refine ⟨z,hz,fun i => ?_⟩
  rw [Nat.cast_sub hn',Nat.cast_one] at hh
  have hf' := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (↑(Q.bill q):ℝ) + 1 by positivity)
  push_cast
  linarith [mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg (α := ℝ) n)]

end Offerings

end Attainable
end
