module

public import RateReview.Proofs.Transfer.Packing

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Transfer
open Effective


variable {g : Net} {b : ℕ → ℚ} {shape : Plant → Prop} {L : Kind → Level}
  {X : Kind} {p : Plant}

def UpperOn (g : Net) (L : Kind → Level) :=
  ∀ X, L X (fun n => (Input n ∧ OnGraph g (plantPart n)) ∧ FeasibleInput .reserve X n)

def FixedHard (g : Net) (shape : Plant → Prop) (L : Kind → Level) (b : ℕ → ℚ) :=
  ∀ X, Hard (L X) (fun n => OnGraph g (readPlant n))
    (fun n => (fun e : Edge (readPlant n) => (b e.val : ℝ)) ∈ region (readPlant n) .reserve X)
    (fun n => shape (readPlant n))

theorem upper_graph (g : Net) : UpperOn g (ordinaryLevel .reserve) := by
  intro X
  have hv := (pr_input.and ((pr_on_graph g).comp pr_plantPart)).computablePred
  refine Stable.reduce (stable_ordinary .reserve X) (ordinary_upper .reserve X) hv Computable.id ?_
  intro n hn
  exact (and_iff_right hn.1).symm

theorem upper_independent (h : ¬Sharing g) : UpperOn g (fun _ => Sigma1) := by
  intro X
  have hv := (pr_input.and ((pr_on_graph g).comp pr_plantPart)).computablePred
  refine stable_Sigma1.reduce (upper_graph g .S) hv Computable.id ?_
  rintro n hn
  have hg : IndependentPlant (plantPart n) :=
    ⟨hn.2.1,hn.2.2.1,by rwa [hn.2.2.2]⟩
  exact (rational_agreement _ hg _ hn.1.2 X .S).trans (and_iff_right hn).symm

theorem size_on (hp : OnGraph g p) : p.links.length = g.links.length :=
  congrArg (fun z : Net => z.links.length) hp.2.2

theorem powers (hb : ∀ i, 0 ≤ b i) (hl : ∀ X, Stable (L X)) (hu : UpperOn g L)
    (hh : FixedHard g shape L b) : GraphLevels g shape L ∧ FixedLevels g shape L b := by
  obtain ⟨l,hal⟩ := price_codes g.links.length b hb
  have hf : Computable (fun n => pack n l) := (pr_pack.comp (Primrec.id.pair (.const l))).to_comp
  constructor
  · intro X
    refine ⟨hu X,Hard.compose (V' := fun n => Input n ∧ OnGraph g (plantPart n))
      (Y' := FeasibleInput .reserve X) (Z' := fun n => shape (plantPart n)) (hh X) hf ?_⟩
    intro n hn hs
    obtain ⟨hl,he⟩ := hal _ (size_on hn)
    rw [unpack_input,unpack_plant,unpack_feasible,he]
    exact ⟨⟨⟨hn.1,hl⟩,hn⟩,hs,Iff.rfl⟩
  · intro X
    refine ⟨Stable.reduce (hl X) (hu X) ((pr_on_graph g).comp pr_readPlant).computablePred hf ?_,hh X⟩
    intro n hn
    obtain ⟨hl',he⟩ := hal _ (size_on hn)
    rw [unpack_input,unpack_plant,unpack_feasible,he]
    exact (and_iff_right ⟨⟨hn.1,hl'⟩,hn⟩).symm

def OneEdge (shape : Plant → Prop) :=
  ∀ g : Net, GraphOK g → g.links ≠ [] → ¬Sharing g →
    Hard Sigma1 (fun n => OnGraph g (readPlant n))
      (fun n => 0 ∈ region (readPlant n) .reserve .S) (fun n => shape (readPlant n))

theorem independent_of_one (h : OneEdge shape) : IndependentLevels shape := by
  intro g hg hne hn
  refine powers (fun _ => le_rfl) (fun _ => stable_Sigma1) (upper_independent hn) (fun X => ?_)
  obtain ⟨l,hal⟩ := price_codes g.links.length (fun _ => 0) (fun _ => le_rfl)
  apply Hard.compose (h g hg hne hn) Computable.id
  intro n hp hshape
  obtain ⟨hl,he⟩ := hal _ (size_on hp)
  have hpi : IndependentPlant (readPlant n) := ⟨hp.1,hp.2.1,by rwa [hp.2.2]⟩
  have h' := rational_agreement _ hpi l hl .S X
  rw [he] at h'
  simp only [Rat.cast_zero] at h' ⊢
  exact ⟨hp,hshape,h'⟩

def PairHard (shape : Plant → Prop) :=
  ∀ g : Net, GraphOK g → g.links ≠ [] → g.links.Nodup → Sharing g →
    ∃ a b, Incident g a b ∧ FixedHard g shape (ordinaryLevel .reserve) (pairPrice a b)

theorem dichotomy_of (h : OneEdge shape) (hs : PairHard shape) : Dichotomy shape := by
  refine ⟨rational_agreement,independent_of_one h,?_⟩
  intro g hg hne hnd hsh
  obtain ⟨a,b,hi,hh⟩ := hs g hg hne hnd hsh
  have hb (i : ℕ) : 0 ≤ pairPrice a b i := by unfold pairPrice; split <;> norm_num
  have h' := powers hb (stable_ordinary .reserve) (upper_graph g) hh
  exact ⟨h'.1,a,b,hi,h'.2⟩

end Transfer

end Attainable
end
