module

public import RateReview.Proofs.Trial.Reduction

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

open Guard Wire

variable {P n j t : ℕ} {R : Prices P} {D : Solver R} {b : Excess} {B : ℝ}
  {S : Style b} {lo : Bool} {z : ℕ → Guard.Call (Cmd D)} {u : ℕ → Cmd D}
  {f : ℕ → Move} {q : ℕ → ℕ} {τ : Attainable.Row} {Y : Kind}


open Transfer
variable {p : Plant}

theorem eleven (hp : network p = hub.net) : p.links.length = 11 :=
  congrArg (fun g => g.links.length) hp

theorem square (hp : network p = hub.net) : SquareIn p (firstEdges 4) := by
  refine ⟨⟨fun _ _ => Fin.ext,fun i => ?_⟩,0,1,2,3,by decide,?_⟩
  · rw [eleven hp]
    exact i.isLt.trans (by decide)
  rw [hp]
  exact ⟨rfl,rfl,rfl,rfl⟩

def quotes (S : Style b) (p : Plant) (e : Edge p) := base S e

theorem quotes_pos (S : Style b) (p) : 0 ≤ quotes S p := fun _ => base_pos ..

def index (R : Prices P) (j : ℕ) := Encodable.encode (R.q j).1

theorem c_index (R : Prices P) : Computable (index R) :=
  Primrec.encode.to_comp.comp (Computable.fst.comp R.c_q)

theorem price_eq (p : Plant) (R : Prices P) (S : Style b) (j) :
    indexPrices p (firstEdges 4) (quotes S p) R.T (parameter (index R j)) =
      price R S false j p := by
  funext e
  simp only [indexPrices,price,rates,parameter,index,Denumerable.ofNat_encode,Bool.false_eq_true,
    ite_false]
  split
  · next hh =>
    have he : (Classical.choose hh).val = e.val := Classical.choose_spec hh
    have hi : e.val < 4 := he ▸ (Classical.choose hh).isLt
    simp [hi,symmetricPrices,he,Prices.budget,channel]
    split_ifs <;> simp_all
  next hh =>
    rw [ite_eq_right (show ¬e.val < 4 from fun h => hh ⟨⟨_,h⟩,rfl⟩)]
    rfl

theorem domain (R : Prices P) (j) : parameter (index R j) ∈ Icc (0:ℝ) (R.T:ℝ) := by
  have h₀ := R.nonnegative j false
  have h₁ := R.nonnegative j true
  rw [mem_Icc,parameter,index,Denumerable.ofNat_encode]
  exact ⟨h₀,sub_nonneg.mp h₁⟩

variable {shape goal : Plant → Prop} {c : LogCode}
  (ha : Geometry.Available shape) (hm : ∀ p, Valid p → shape p → goal p)


include ha hm

theorem common (R : Prices P) (S : Style b) (hf : Funded P false b) :
    ∃ (p : Plant) (j : Pricing 4) (a : Edge p → ℚ) (T : ℚ),
      Valid p ∧ CommonPeak p P ∧ goal p ∧ SquareIn p j ∧ 0 ≤ a ∧ 0 < T ∧
      (∀ t ∈ Icc (0 : ℝ) (T : ℝ), Margins (extractRates p j (indexPrices p j a T t)) T) ∧
      ∀ τ Y, CompleteOn (burstLevel b τ Y)
        (fun n => parameter n ∈ Icc (0 : ℝ) (T : ℝ))
        (fun n => indexPrices p j a T (parameter n) ∈ burstRegion p τ Y b) := by
  obtain ⟨q,_,hq⟩ := instance_family ha hm R S hf
  obtain ⟨hv,hc,hs,hg,he⟩ := hq 0
  refine ⟨q 0,firstEdges 4,quotes S _,R.T,hv,hc,hs,square hg,quotes_pos S _,R.pos,
    fun t _ => index_margins (square hg).1 _ _ _,fun τ Y =>
      ⟨index_upper hv hc _ (quotes_pos S _) _ _ _ _,fun L hL => ?_⟩⟩
  obtain ⟨f,hf,h⟩ := hard hL
  refine ⟨_,(c_index R).comp ((pr_number (Contest.target τ Y b)).comp hf).to_comp,
    fun n => ⟨domain R _,trivial,?_⟩⟩
  dsimp only
  rw [price_eq]
  exact (h n).trans (he τ Y (f n) (by simp)).symm

end Trial

end Attainable
end
