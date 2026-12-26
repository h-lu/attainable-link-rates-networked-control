module

public import RateReview.Proofs.Finite.Memory

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Automata
open Effective


open Metric QE

/-- Among n points of the joint target labelled by memory states there are
two with equal labels within the specified distance. -/
def Packed (p : Plant) (M : ℕ) (δ : ℝ) (n : ℕ) :=
  ∀ (l : List ℕ), l ∈ words (List.range M) n → ∀ x : ℕ → State p,
    (∀ i < n, x i ∈ target p) →
    ∃ i < n, ∃ j < i, l.getD i 0 = l.getD j 0 ∧ dist (x i) (x j) ≤ δ

theorem packed_exists {p : Plant} (hp : Valid p) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, Packed p M δ n := by
  have hc : IsCompact (target p) := hp.2.2.2.2.2.2.2
  obtain ⟨s,_,hs,hcov⟩ := hc.finite_cover_balls (half_pos hδ)
  let := hs.fintype
  let n := Fintype.card (Fin M × s) + 1
  refine ⟨n,?_⟩
  intro l hl x hx
  have hc (i : Fin n) : ∃ a : s, dist (x i) a.val < δ/2 := by
    obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp (hcov (hx i i.isLt))
    exact ⟨⟨a,ha⟩,ha'⟩
  choose c hc using hc
  have hlt (i : Fin n) : l.getD i 0 < M := by
    obtain ⟨he,hv⟩ := mem_words.mp hl
    have hi : i.val < l.length := he.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_range.mp (hv _ (List.getElem_mem _))
  let g (i : Fin n) : Fin M × s := (⟨_,hlt i⟩,c i)
  have close (i j : Fin n) (h : g i = g j) :
      l.getD i.val 0 = l.getD j.val 0 ∧ dist (x i) (x j) ≤ δ := by
    have he : c i = c j := congrArg Prod.snd h
    refine ⟨congrArg (fun a : Fin M × s => a.1.val) h,
      (dist_triangle_right _ _ (c i).val).trans ?_⟩
    have hj := hc j
    rw [← he] at hj
    linarith [hc i]
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [n])
  rcases hij.lt_or_gt with h | h
  · exact ⟨j,j.isLt,i,h,close j i he.symm⟩
  · exact ⟨i,i.isLt,j,h,close i j he⟩

abbrev PackingQuery := Plant × ℕ × Fraction × ℕ

def packingD (z : PackingQuery) (l : List ℕ) : DNF :=
  let p := z.1
  let n := z.2.2.2
  allN (n * width p) (impD
    (everyD (List.range n) fun i => goalD p (stateVars p (i*width p)))
    (anyD (List.range n) fun i => anyD (List.range i) fun j =>
      andD (boolD (decide (l.getD i 0 = l.getD j 0)))
        (cubeD p (constS z.2.2.1,stateVars p (j*width p),stateVars p (i*width p)))))

def packingTest (z : PackingQuery) :=
  ∀ l ∈ words (List.range z.2.1) z.2.2.2, Sat [] (packingD z l)

@[fun_prop] theorem pr_packingD :
    Primrec (fun z : PackingQuery × List ℕ => packingD z.1 z.2) := by
  unfold packingD; fun_prop

@[fun_prop] theorem pr_packingTest : PrimrecPred packingTest := by
  unfold packingTest; fun_prop

theorem packing_iff (p : Plant) (M : ℕ) (δ : Fraction) (n : ℕ) (hδ : 0 ≤ rat δ) :
    packingTest (p,M,δ,n) ↔ Packed p M (rat δ) n := by
  refine forall_congr' fun l => imp_congr_right fun _ => ?_
  dsimp only [packingD]
  rw [sat_all_path]
  refine forall_congr' fun x => ?_
  rw [sat_imp,sat_every,sat_any]
  simp only [sat_any,List.mem_range,sat_and,sat_bool,decide_eq_true_eq]
  refine imp_congr ?_ ?_
  · exact forall_congr' fun i => imp_congr_right fun hi => (path_slot x [] hi).goal
  · refine exists_congr fun i => and_congr_right fun hi =>
      exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ => ?_
    rw [sat_cube _ (path_slot x [] (hj.trans hi)) (path_slot x [] hi),val_const,
      ← closedBall_cube (Rat.cast_nonneg.mpr hδ),mem_closedBall]

end Automata

end Attainable
end
