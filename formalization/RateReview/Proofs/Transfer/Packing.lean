module

public import RateReview.Proofs.Transfer.Stable

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Transfer
open Effective


def pack (m : ℕ) (b : List Fraction) := Nat.pair m (Encodable.encode b)

@[fun_prop] theorem pr_pack : Primrec (fun t : ℕ × List Fraction => pack t.1 t.2) :=
  Primrec₂.natPair.comp .fst (Primrec.encode.comp .snd)

@[simp] theorem unpack_plant (m b) : plantPart (pack m b) = readPlant m := by
  simp [pack,plantPart]

@[simp] theorem unpack_price (m b) : pricePart (pack m b) = b := by simp [pack,pricePart]

@[simp] theorem unpack_input (m b) :
    Input (pack m b) ↔ Valid (readPlant m) ∧ LegalPrices (readPlant m) b := by
  unfold Input inputRate LegalPrices
  rw [unpack_price,unpack_plant]

@[simp] theorem unpack_feasible (m b τ X) :
    FeasibleInput τ X (pack m b) ↔ prices (readPlant m) b ∈ region (readPlant m) τ X := by
  unfold FeasibleInput inputRate
  rw [unpack_price,unpack_plant]

@[simp] theorem unpack_burst (m b τ X c) :
    inputRate (pack m b) ∈ burstRegion (plantPart (pack m b)) τ X c ↔
      prices (readPlant m) b ∈ burstRegion (readPlant m) τ X c := by
  unfold inputRate
  rw [unpack_price,unpack_plant]

def joint (p : Plant) (b : List Fraction) := pack (Encodable.encode p) b

@[fun_prop] theorem pr_joint : Primrec (fun t : Plant × List Fraction => joint t.1 t.2) := by
  unfold joint
  fun_prop

@[simp] theorem joint_plant (p b) : plantPart (joint p b) = p := by simp [joint]

@[simp] theorem joint_input (p b) :
    Input (joint p b) ↔ Valid p ∧ LegalPrices p b := by simp [joint]

@[simp] theorem joint_feasible (p b τ X) :
    FeasibleInput τ X (joint p b) ↔ prices p b ∈ region p τ X := by rw [joint,unpack_feasible,read_encode]

@[simp] theorem joint_burst (p b τ X c) :
    inputRate (joint p b) ∈ burstRegion (plantPart (joint p b)) τ X c ↔
      prices p b ∈ burstRegion p τ X c := by rw [joint,unpack_burst,read_encode]

theorem price_codes (n : ℕ) (b : ℕ → ℚ) (hb : ∀ i, 0 ≤ b i) :
    ∃ l : List Fraction, ∀ p : Plant, p.links.length = n →
      LegalPrices p l ∧ prices p l = (fun e => (b e.val : ℝ)) := by
  choose a ha using (fun i => rat_fraction (b i))
  refine ⟨(List.range n).map a,fun p hp => ?_⟩
  have he : prices p ((List.range n).map a) = (fun e => (b e.val : ℝ)) := by
    funext e
    have hi : e.val < n := hp ▸ e.isLt
    simp [prices,List.getD,hi,ha]
  refine ⟨⟨by simp [hp],?_⟩,he⟩
  rw [he]
  intro e
  change (0 : ℝ) ≤ b e.val
  exact_mod_cast hb e

theorem pr_on_graph (g : Net) : PrimrecPred (OnGraph g) := by
  have h : PrimrecPred (fun p : Plant => p.nodes.length = g.count ∧ p.links = g.links) := by
    fun_prop
  refine (pr_valid.and ((pr_commonPeak.comp (Primrec.id.pair (.const 2))).and h)).of_eq ?_
  intro p
  cases g
  simp [network,OnGraph]

end Transfer

end Attainable
end
