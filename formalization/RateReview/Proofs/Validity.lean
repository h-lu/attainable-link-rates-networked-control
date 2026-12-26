module

public import RateReview.Proofs.CompactDecision

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def eqF (a b : Fraction) : Prop := rat a = rat b
def sameVec (u v : List Fraction) : Prop := u.map rat = v.map rat
def distinct (a : List (List Fraction)) : Prop := (a.map fun u => u.map rat).Nodup

@[fun_prop] theorem pr_eqF : PrimrecPred (fun z : Fraction × Fraction => eqF z.1 z.2) :=
  (PrimrecPred.and (PrimrecRel.comp pr_fraction_le .fst .snd)
    (PrimrecRel.comp pr_fraction_le .snd .fst)).of_eq fun _ => le_antisymm_iff.symm

@[fun_prop] theorem pr_sameVec :
    PrimrecPred (fun z : List Fraction × List Fraction => sameVec z.1 z.2) := by
  apply (show PrimrecPred (fun z : List Fraction × List Fraction =>
      z.1.length = z.2.length ∧ ∀ i < z.1.length,
        eqF (z.1.getD i (0,0)) (z.2.getD i (0,0))) by fun_prop).of_eq
  rintro ⟨u,v⟩
  change (u.length = v.length ∧ ∀ i < u.length, _) ↔ _
  constructor
  · rintro ⟨he,h⟩
    apply List.ext_getElem (by simpa)
    intro i hi hj
    simp only [List.length_map] at hi hj
    simpa only [eqF,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getElem_map] using h i hi
  · intro h
    have he : u.length = v.length := by simpa using congrArg List.length h
    refine ⟨he,fun i hi => ?_⟩
    have h' := congrArg (fun l : List ℚ => l.getD i 0) h
    simp only [eqF,List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem v _ (he ▸ hi : i < v.length)]
    simpa only [List.getD_eq_getElem (u.map rat) _ (by simpa using hi : i < (u.map rat).length),
      List.getD_eq_getElem (v.map rat) _ (by simpa [← he] using hi : i < (v.map rat).length),
      List.getElem_map] using h'

theorem pr_pairwise {α : Type} [Primcodable α] {R : α → α → Prop} (d : α)
    (h : PrimrecRel R) : PrimrecPred (List.Pairwise R) := by
  apply (show PrimrecPred (fun l : List α => ∀ i < l.length, ∀ j < i,
      R (l.getD j d) (l.getD i d)) by
    exact PR.forall_lt Primrec.list_length (PR.forall_lt .snd
      (h.comp (by fun_prop) (by fun_prop)))).of_eq
  intro l
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using h j hj i hij
  · intro h i hi j hj
    rw [List.getD_eq_getElem _ _ (hj.trans hi),List.getD_eq_getElem _ _ hi]
    exact h _ _ _ _ hj

@[fun_prop] theorem pr_distinct : PrimrecPred distinct := by
  have h : PrimrecRel (fun u v => ¬ sameVec u v) := pr_sameVec.not
  exact (pr_pairwise [] h).of_eq fun l => by
    rw [distinct,List.nodup_iff_pairwise_ne,List.pairwise_map]
    rfl

@[fun_prop] theorem pr_uses : PrimrecPred (fun z : ℕ × Poly => Uses z.1 z.2) := by
  unfold Uses; fun_prop

@[fun_prop] theorem pr_syntax : PrimrecPred (fun z : ℕ × Formula => SyntaxOK z.1 z.2) := by
  unfold SyntaxOK; fun_prop

def totalD (d : LocalData) : DNF :=
  allN d.2.1.length (anyD (List.range d.2.2.length) fun i =>
    holdsD (d.2.2.getD i []) (slots 0 d.2.1.length))

def localTest (d : LocalData) : Prop :=
  let m := (d.1.getD 0 []).length
  d.1 ≠ [] ∧ distinct d.1 ∧
  (∀ u ∈ d.1, u.length = m) ∧ (∀ f ∈ d.2.1, Uses (d.2.1.length + m) f) ∧
  d.2.2 ≠ [] ∧ (∀ s ∈ d.2.2, SyntaxOK d.2.1.length s) ∧ Sat [] (totalD d)

@[fun_prop] theorem pr_totalD : Primrec totalD := by unfold totalD; fun_prop

@[fun_prop] theorem pr_localTest : PrimrecPred localTest := by unfold localTest; fun_prop

theorem local_correct (p : Plant) (v : Vertex p) : localTest (dataAt p v.val) ↔ LocalOK p v := by
  have he : Sat [] (totalD (p.nodes.get v)) ↔ ∀ x, ∃ y, Reading p v x y := by
    rw [totalD,sat_all_vec]
    apply forall_congr'
    intro x
    have hv := values_slots (List.ofFn x) []
    rw [List.length_ofFn] at hv
    simp only [sat_any,List.mem_range,sat_holds,hv,Reading]
    rfl
  rw [dataAt_fin]
  unfold localTest
  simp only [he]
  rfl

def graphTest (p : Plant) : Prop := GraphOK (network p)
def positiveF (a : Fraction) : Prop := 0 < rat a

@[fun_prop] theorem pr_graphTest : PrimrecPred graphTest := by
  unfold graphTest GraphOK network; fun_prop

@[fun_prop] theorem pr_positiveF : PrimrecPred positiveF :=
  (PrimrecRel.comp pr_fraction_le .id (.const (0,0))).not.of_eq fun a => by
    simp [positiveF,show rat (0,0) = 0 by simp [rat]]

@[fun_prop] theorem pr_valid : PrimrecPred Valid := by
  apply (show PrimrecPred (fun p : Plant =>
    graphTest p ∧ p.peaks.length = p.links.length ∧ (∀ k ∈ p.peaks, 2 ≤ k) ∧
    (∀ i ∈ List.range p.nodes.length, localTest (dataAt p i)) ∧ positiveF p.depth ∧
    SyntaxOK (width p) p.goal ∧ (target p).Nonempty ∧ IsCompact (target p)) by fun_prop).of_eq
  intro p
  rw [Valid,width_flatten,forall_range (local_correct p)]; rfl

def goodPrice (a : Fraction) := (0 : ℝ) ≤ rat a
@[fun_prop] theorem pr_goodPrice : PrimrecPred goodPrice := pr_nonneg

@[fun_prop] theorem pr_input : PrimrecPred Input := by
  apply (show PrimrecPred (fun n => Valid (plantPart n) ∧
      (pricePart n).length = (plantPart n).links.length ∧
      ∀ i ∈ List.range (plantPart n).links.length, goodPrice ((pricePart n).getD i (0,0)))
        by fun_prop).of_eq
  intro n
  unfold Input
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_range fun _ => Iff.rfl

end Effective

end Attainable
end
