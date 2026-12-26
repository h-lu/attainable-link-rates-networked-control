module

public import RateReview.Proofs.Slow.Sites

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Slow
open Effective Necessity QE


variable {α β : Type} [Primcodable α] [Primcodable β]

theorem c_initial {n : α → ℕ} {f : α → ℕ → β} (hn : Computable n)
    (hf : Computable (fun z : α × ℕ => f z.1 z.2)) :
    Computable (fun a => initial (f a) (n a)) := by
  let g := fun z : α × ℕ × List β => z.2.2 ++ [f z.1 z.2.1]
  have hg : Computable g := by
    have hp : Primrec (fun w : List β × β => w.1 ++ [w.2]) := by fun_prop
    exact hp.to_comp.comp ((Computable.snd.comp .snd).pair
      (hf.comp (.pair .fst (.comp .fst .snd))))
  apply (Computable.nat_rec (h := Function.curry g) hn (Computable.const ([] : List β)) hg).of_eq
  intro a
  generalize n a = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [initial_succ]
    exact congrArg (· ++ [f a m]) ih

theorem c_forall {n : α → ℕ} {P : α → ℕ → Prop} (hn : Computable n)
    (hP : ComputablePred (fun z : α × ℕ => P z.1 z.2)) :
    ComputablePred (fun a => ∀ i < n a, P a i) := by
  have hp : PrimrecPred (fun l : List Bool => ∀ b ∈ l, b = true) := by fun_prop
  apply (preimage hp.computablePred
    (c_initial (f := fun a i => decide (P a i)) hn hP.decide)).of_eq
  intro a
  simp [initial]

def height (A : BoundArray) (j s : ℕ) := s+1 +
  (initial (fun i => A (i,stage j s+1)) (s+1)).sum

theorem height_pos (A : BoundArray) (j s : ℕ) : 0 < height A j s := by
  unfold height
  omega

theorem le_height (A : BoundArray) {i j s : ℕ} (hi : i ≤ s) :
    A (i,stage j s+1) ≤ height A j s := by
  apply le_trans _ (Nat.le_add_left _ _)
  apply List.single_le_sum (fun _ _ => Nat.zero_le _)
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

theorem c_height {A : BoundArray} (hA : Computable A) :
    Computable (fun z : ℕ × ℕ => height A z.1 z.2) := by
  have h : Computable (fun z : ℕ × ℕ =>
      initial (fun i => A (i,stage z.1 z.2+1)) (z.2+1)) := by
    apply c_initial (Primrec.to_comp (by fun_prop))
    exact hA.comp (Primrec.to_comp (by fun_prop))
  exact PR.nadd.to_comp.comp ((Primrec.to_comp (by fun_prop)).pair (pr_sum.to_comp.comp h))

def links (v : ℕ × ℕ) : Pricing 2 := fun i => if i = 0 then v.1 else v.2
abbrev RunTest := Plant × (ℕ × ℕ) × ℕ × RatVec 2

def test (τ : Row) (t : RunTest) : Prop :=
  ∃ l ∈ tables t.1 t.2.2.1, wins τ (t.1,l,t.2.2.1) ∧
    ∀ i, under (costCode (t.1,l) (links t.2.1 i,0,t.2.2.1))
      (oneLog (mulF (get i t.2.2.2) (natF t.2.2.1)))

theorem pr_test (τ : Row) : PrimrecPred (test τ) := by
  unfold test
  apply PR.exists_mem (by fun_prop)
  apply PrimrecPred.and (by fun_prop)
  apply pr_forall_fin
  intro i
  unfold links
  by_cases hi : i = 0 <;> simp only [hi,ite_true,ite_false] <;> fun_prop

variable {p : Plant} {v : ℕ × ℕ} {τ : Row} {n : ℕ}

theorem test_region (hb : BinaryDesign p (links v)) {b : RatVec 2}
    (hn : 0 < n) (ht : test τ (p,v,n,b)) :
    point b ∈ pricedRegion p (links v) τ .A := by
  obtain ⟨l,_,⟨r,hr,hs⟩,H⟩ := ht
  have hp := hb.1
  let s := coded p (table l)
  obtain ⟨q,hq,hqr⟩ : ∃ q : ℚ, Radius τ q ∧ (q : ℝ) ≤ r := by
    cases τ with
    | base => exact ⟨1,Rat.cast_one,by rw [Rat.cast_one]; exact le_of_eq (Eq.symm hr)⟩
    | reserve =>
      obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (show 1 < r from hr)
      exact ⟨q,hq,hqr.le⟩
  let m := fun e => average (cost s e) 0 n
  have hm : m ∈ means p τ := ⟨s,q,n,coded_legal hp _,hq,hn,SafeThrough.mono hs hqr,rfl⟩
  apply priced_upper p (links v) τ .A _ (extract_region hb (means_subset_region hp τ .A hm))
  intro i
  rw [extract_apply hb.2.2]
  unfold m s
  rw [average,div_le_iff₀ (Nat.cast_pos.mpr hn),← costCode_eq hp]
  simpa [point,Necessity.get,under,selected] using H i

theorem test_of_bound (hb : BinaryDesign p (links v)) {a : Protocol p} {N : ℕ → ℕ}
    {j k : ℕ} (hs : Safe p τ a) (hN : WindowBound a (fill p (links v) (z j)) N)
    (hk : 1 ≤ k) (hn : N k ≤ n) : test τ (p,v,n,shift j k) := by
  obtain ⟨r,hr,hl,hsa⟩ := hs
  have ha := agree_initial p n (serial a)
  refine ⟨_,serial_table a n,⟨r,hr,(ha.safe hb.1 r).mpr ((serial_safe hl _ _).mpr (hsa _))⟩,fun i => ?_⟩
  have hi := (hN k hk).2 (selected hb.2.2 i) 0 n hn
  rw [fill_selected hb.2.2,average,div_le_iff₀ (Nat.cast_pos.mpr ((hN k hk).1.trans hn))] at hi
  have he := ha.costCode hb.1 (selected hb.2.2 i) (a := 0) (n := n) (by omega)
  simp only [cost,blockCost,serial_time hl] at he
  simp only [blockCost,cost] at hi
  rw [← he] at hi
  have hz : (rat (get i (shift j k)) : ℝ) = z j i + tolerance k :=
    congrFun (point_shift j k) i
  simpa only [under,oneLog_val,rat_mulF,Rat.cast_mul,natF_val,hz,selected] using hi

def data (j : ℕ) := Denumerable.ofNat (ℕ × (ℕ × ℕ) × ℕ) j
def row (a : ℕ) := if a = 0 then Row.base else Row.reserve

def stop (A : BoundArray) (j s : ℕ) :=
  test (row (data j).2.2) (readPlant (data j).1,(data j).2.1,height A j s,shift j (stage j s+1))

theorem c_stop {A : BoundArray} (hA : Computable A) :
    ComputablePred (fun t : ℕ × ℕ => stop A t.1 t.2) := by
  have h : Computable (fun t : ℕ × ℕ => (readPlant (data t.1).1,(data t.1).2.1,
      height A t.1 t.2,shift t.1 (stage t.1 t.2+1))) :=
    .pair (Primrec.to_comp (by unfold data; fun_prop))
      (.pair (Primrec.to_comp (by unfold data; fun_prop))
        (.pair (c_height hA) (Primrec.to_comp (by fun_prop))))
  have h' : ComputablePred (fun t : ℕ × ℕ => (data t.1).2.2 = 0) :=
    PrimrecPred.computablePred (by unfold data; fun_prop)
  apply (disjunction (conjunction h' (preimage (pr_test .base).computablePred h))
    (conjunction h'.not (preimage (pr_test .reserve).computablePred h))).of_eq
  intro a
  by_cases he : (data a.1).2.2 = 0 <;> simp [stop,row,he]

theorem assigned (p : Plant) (g : Pricing 2) (τ : Row) :
    ∃ j v, g = links v ∧ ∀ A s,
      stop A j s ↔ test τ (p,v,height A j s,shift j (stage j s+1)) := by
  obtain ⟨c,hc⟩ : ∃ c, row c = τ := by cases τ; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩
  let v := (g 0,g 1)
  let j := Encodable.encode (Encodable.encode p,v,c)
  have he : data j = (Encodable.encode p,v,c) := Denumerable.ofNat_encode _
  refine ⟨j,v,?_,fun A s => by simp [stop,he,hc]⟩
  funext i
  fin_cases i <;> rfl

end Slow

end Attainable
end
