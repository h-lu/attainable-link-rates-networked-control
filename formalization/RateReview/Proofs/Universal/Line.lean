module

public import RateReview.Proofs.Universal.Digits

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Universal
open Effective Grid

open MeasureTheory PolishSpace
open scoped Topology

variable {a b c z : Bits} {x y : ℕ → ℕ} {k m n i j : ℕ}

def start (b : Bool) : Fraction := if b then (14,31) else (11,31)

def coord (b : Bool) (a : Bits) : ℝ := rat (start b) + value a / 32
def embed (a z : Bits) := coord false (pad (weave a z))
def chooseAt (z : Bits) := coord true (pad z)

theorem coord_false (a) : coord false a = 11/32 + value a / 32 := by
  norm_num [coord,start,rat]

theorem coord_true (a) : coord true a = 7/16 + value a / 32 := by
  norm_num [coord,start,rat]

theorem embed_mem (a z) : embed a z ∈ Icc (1/3:ℝ) (3/8) := by
  rw [embed,coord_false]
  constructor <;> linarith [nonneg (pad (weave a z)),le_one (pad (weave a z))]

theorem coord_mem (a) : coord true a ∈ selectorInterval := by
  rw [coord_true,selectorInterval]
  constructor <;> linarith [nonneg a,le_one a]

theorem coord_onto {t : ℝ} (ht : t ∈ selectorInterval) : ∃ a, coord true a = t := by
  obtain ⟨a,ha⟩ := values (r := 32 * (t-7/16)) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨a,by rw [coord_true,ha]; ring⟩

theorem continuous_coord (b) : Continuous (coord b) :=
  continuous_const.add (continuous_value.div_const _)

theorem continuous_embed : Continuous (fun p : Bits × Bits => embed p.1 p.2) :=
  (continuous_coord false).comp (continuous_pad.comp continuous_weave)

theorem continuous_embed_left (a) : Continuous (embed a) := by
  have h : Continuous (fun z : Bits => (a,z)) := continuous_const.prodMk continuous_id
  have hc := continuous_embed.comp h
  exact hc.congr (fun _ => rfl)

theorem continuous_choice : Continuous chooseAt := (continuous_coord true).comp continuous_pad

theorem unique {u : Bool} (h : coord u (pad a) = coord u b) : pad a = b := by
  unfold coord at h
  apply precise
  linarith

theorem injective (h : embed a b = embed c z) : a = c ∧ b = z :=
  injective_weave (injective_weave (unique h)).1

theorem nonBorel {S : Set ℝ} (h : ∀ a z, embed a z ∈ S ↔ V a z) : ¬MeasurableSet S := by
  intro hm
  have he : {z | V z z} = (fun z => embed z z) ⁻¹' S := by
    ext z; exact (h z z).symm
  apply diagonal
  rw [he]
  exact hm.preimage (continuous_embed.comp (continuous_id.prodMk continuous_id)).measurable

end Universal

end Attainable
end
