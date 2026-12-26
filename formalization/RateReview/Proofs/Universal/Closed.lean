module

public import RateReview.Proofs.Realize.Range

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

abbrev Node := List Bool × List ℕ
def index (p : Node) := Encodable.encode p

@[fun_prop] theorem pr_index : Primrec index := Primrec.encode

def Has (a z : Bits) (y : ℕ → ℕ) :=
  ∀ n, a (index (initial z n,initial y n)) = true

def V (a z : Bits) := ∃ y, Has a z y

theorem initial_tend {α : Type} [TopologicalSpace α] (d : α)
    {f : ℕ → ℕ → α} {g : ℕ → α} (h : ∀ n, initial (f n) n = initial g n) :
    Tendsto f atTop (𝓝 g) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [← getD_initial (f := g) hn d,h n |>.symm,getD_initial hn]

theorem closed_code {F : Set (Bits × (ℕ → ℕ))} (hF : IsClosed F) :
    ∃ a, ∀ z y, Has a z y ↔ (z,y) ∈ F := by
  let v (p : Bits × (ℕ → ℕ)) (k : ℕ) : Node := (initial p.1 k,initial p.2 k)
  let Q (i : ℕ) := ∃ p ∈ F, ∃ n, index (v p n) = i
  refine ⟨fun i => decide (Q i),fun z y => ?_⟩
  simp only [Has,decide_eq_true_eq]
  constructor
  · intro h
    choose p hp l hl using h
    have he (n) : v (p n) n = (initial z n,initial y n) := by
      have hh := Encodable.encode_injective (hl n)
      have hn := congrArg List.length (congrArg Prod.fst hh)
      simp only [v,length_initial] at hn
      rwa [hn] at hh
    exact hF.mem_of_tendsto (f := p)
      ((initial_tend false (f := fun n => (p n).1) (g := z) (fun n => congrArg Prod.fst (he n))).prodMk_nhds
        (initial_tend 0 (f := fun n => (p n).2) (g := y) (fun n => congrArg Prod.snd (he n))))
      (.of_forall hp)
  exact fun h n => ⟨_,h,n,rfl⟩

theorem representation {S : Set Bits} (hs : MeasurableSet S) :
    ∃ a, ∀ z, V a z ↔ z ∈ S := by
  let : PolishSpace Bits := PolishSpace.mk
  obtain ⟨X,hX,hP,f,hf,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs.analyticSet
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨fun _ => false,fun z => by simp [V,Has]⟩
  | inr h =>
    obtain ⟨g,hg,ho⟩ := exists_nat_nat_continuous_surjective X
    obtain ⟨a,ha⟩ := closed_code (F := {p | f (g p.2) = p.1})
      (isClosed_eq (hf.comp (hg.comp continuous_snd)) continuous_fst)
    refine ⟨a,fun z => ?_⟩
    simp only [V,ha,mem_ofPred_eq]
    change z ∈ range (f ∘ g) ↔ _
    rw [ho.range_comp]

theorem diagonal : ¬ MeasurableSet {z | V z z} := by
  intro h
  obtain ⟨a,ha⟩ := representation h.compl
  exact iff_not_self (ha a)

end Universal

end Attainable
end
