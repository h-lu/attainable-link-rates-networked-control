module

public import RateReview.Proofs.Index.Hard

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Borel
open Effective Grid Relay Scroll

variable {α X Y Z : Type} [MeasurableSpace α] {i k n m : ℕ}
    {f : α → X} {g : α → Y} {u : α → ℕ → X} {v : α → ℕ → Y}


/-- Countable-valued data on a measurable parameter space. -/
structure Read (f : α → X) : Prop where
  count : (range f).Countable
  test : ∀ P : X → Prop, MeasurableSet {x | P (f x)}

def Reads (u : α → ℕ → X) := ∀ k, Read (fun x => u x k)

theorem exists_set [Countable X] {P : α → X → Prop}
    (h : ∀ k, MeasurableSet {x | P x k}) : MeasurableSet {x | ∃ k, P x k} := by
  rw [ofPred_exists]; exact MeasurableSet.iUnion h

theorem all_set [Countable X] {P : α → X → Prop}
    (h : ∀ k, MeasurableSet {x | P x k}) : MeasurableSet {x | ∀ k, P x k} := by
  rw [ofPred_forall]; exact MeasurableSet.iInter h

theorem Read.const (z : X) : Read (fun _ : α => z) := by
  refine ⟨(countable_singleton z).mono (by simp),fun P => ?_⟩
  by_cases hp : P z <;> simp [hp]

theorem Read.map (h : Read f) (d : X → Y) : Read (fun x => d (f x)) :=
  ⟨(h.count.image d).mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self x,rfl⟩),
    fun P => h.test (P ∘ d)⟩

theorem Read.bind (h : Read f) {a : X → α → Y} (ha : ∀ z, Read (a z)) :
    Read (fun x => a (f x) x) := by
  refine ⟨(h.count.biUnion (t := fun z _ => range (a z))
    (fun z _ => (ha z).count)).mono ?_,fun P => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨f x,mem_iUnion.mpr ⟨mem_range_self _,mem_range_self _⟩⟩
  have he : {x | P (a (f x) x)} =
      ⋃ z ∈ range f, {x | f x = z} ∩ {x | P (a z x)} := by
    ext x; simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hx => ⟨_,mem_range_self _,rfl,hx⟩,by rintro ⟨_,_,rfl,hx⟩; exact hx⟩
  rw [he]
  exact MeasurableSet.biUnion h.count
    (fun z _ => (h.test (· = z)).inter ((ha z).test P))

theorem Read.pair (h : Read f) (hg : Read g) : Read (fun x => (f x,g x)) :=
  h.bind (a := fun z x => (z,g x)) (fun z => hg.map (Prod.mk z))

theorem Read.measurable [MeasurableSpace X] (h : Read f) : Measurable f :=
  fun S _ => h.test (· ∈ S)

theorem read_of_countable [Countable X] (h : ∀ y, MeasurableSet {x | f x = y}) : Read f := by
  refine ⟨to_countable _,fun P => ?_⟩
  have he : {x | P (f x)} = ⋃ y ∈ {y | P y}, {x | f x = y} := by ext; simp
  rw [he]
  exact MeasurableSet.biUnion (to_countable _) (fun z _ => h z)

theorem read [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (h : Measurable f) : Read f :=
  read_of_countable fun z => (measurableSet_singleton z).preimage h

theorem Reads.get (h : Reads u) {i : α → ℕ} (hi : Read i) :
    Read (fun x => u x (i x)) :=
  hi.bind (a := fun n x => u x n) h

theorem Reads.take (h : Reads u) (n : ℕ) : Read (fun x => initial (u x) n) := by
  induction n with
  | zero => exact Read.const []
  | succ n ih =>
    simp only [initial_succ]
    exact (ih.pair (h n)).map fun z => z.1++[z.2]

theorem search {P : α → ℕ → Prop} (hp : ∀ n, MeasurableSet {x | P x n})
    (h : ∀ x, ∃ n, P x n) : ∃ m, Read m ∧ ∀ x, P x (m x) := by
  exact ⟨_,read (Measurable.find (f := fun n _ => n) (p := fun n x => P x n)
    (fun _ => measurable_const) hp h),fun x => Nat.find_spec (h x)⟩

end Borel

end Attainable
end
