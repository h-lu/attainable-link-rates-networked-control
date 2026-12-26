module

public import RateReview.Proofs.Rates.Tests

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Description
variable (D : Description d β fast)

abbrev Index := ℕ × ℕ × ℕ

def ValidCut (w : Index) (q : RatVec d) := ∀ i,
  (∀ r < w.2.1+1, ∃ s < w.2.2+1, point q i ≤ point (D.value (w.1,r,s)) i) ∧
  ∃ r < w.2.1+1, ∀ s < w.2.2+1, point (D.value (w.1,r,s)) i ≤ point q i

theorem c_cut : ComputablePred (fun z : Index × RatVec d => D.ValidCut z.1 z.2) := by
  have hv := D.cv
  unfold ValidCut
  apply c_all; intro i
  apply conjunction
  · apply Slow.c_forall (by fun_prop)
    apply c_exists (by fun_prop)
    exact c_point_le i (by fun_prop) (hv.comp (by fun_prop))
  apply c_exists (by fun_prop)
  apply Slow.c_forall (by fun_prop)
  exact c_point_le i (hv.comp (by fun_prop)) (by fun_prop)

theorem has_cut (w : Index) : ∃ q, D.ValidCut w q := by
  let v := fun (i : Fin d) r s => point (D.value (w.1,r,s)) i
  have hs : ∀ i r, ∃ s < w.2.2+1, ∀ t < w.2.2+1, v i r t ≤ v i r s := by
    intro i r
    obtain ⟨s,h,he⟩ := Finset.exists_max_image (Finset.range (w.2.2+1))
      (v i r) ⟨0,by simp⟩
    exact ⟨s,Finset.mem_range.mp h,fun t ht => he t (Finset.mem_range.mpr ht)⟩
  choose s hs he using hs
  have hr : ∀ i, ∃ r < w.2.1+1, ∀ t < w.2.1+1, v i r (s i r) ≤ v i t (s i t) := by
    intro i
    obtain ⟨r,h,he⟩ := Finset.exists_min_image (Finset.range (w.2.1+1))
      (fun r => v i r (s i r)) ⟨0,by simp⟩
    exact ⟨r,Finset.mem_range.mp h,fun t ht => he t (Finset.mem_range.mpr ht)⟩
  choose r hr hq using hr
  exact ⟨fun i => D.value (w.1,r i,s i (r i)) i,fun i =>
    ⟨fun t ht => ⟨_,hs i t,hq i t ht⟩,_,hr i,he i (r i)⟩⟩

structure Cuts where
  sample : Index → RatVec d
  comp : Computable sample
  spec : ∀ w, D.ValidCut w (sample w)

theorem cuts : Nonempty D.Cuts := by
  obtain ⟨s,hs,h⟩ := c_choose (License.zero d) D.c_cut D.has_cut
  exact ⟨s,hs,h⟩

namespace Cuts
variable {D} (F : D.Cuts)

theorem le (hr : r ≤ n) (s i) : point (F.sample (j,n,s)) i ≤ D.height j r i := by
  obtain ⟨t,_,ht⟩ := (F.spec (j,n,s) i).1 r (by dsimp; omega)
  exact ht.trans (D.below ..)

theorem bound (w) : point (F.sample w) ∈ box d β := by
  intro i
  obtain ⟨t,_,ht⟩ := (F.spec w i).1 0 (by omega)
  obtain ⟨r,_,hr⟩ := (F.spec w i).2
  exact ⟨(D.bound _ i).1.trans (hr 0 (by omega)),ht.trans (D.bound _ i).2⟩

theorem exact_at (hf : fast = true) (hs : s ≤ k) (j i) :
    point (D.value (j,0,s)) i ≤ point (F.sample (j,0,k)) i := by
  obtain ⟨r,_,hr⟩ := (F.spec (j,0,k) i).2
  have hh := hr s (by dsimp; omega)
  simpa [D.same hf] using hh

theorem reaches (j n i) {ε : ℝ} (he : 0 < ε) :
    ∃ s, ∀ k ≥ s, D.target j i < point (F.sample (j,n,k)) i + ε := by
  choose t ht using (fun r => D.approximates j r i he)
  obtain ⟨s,hs⟩ := ((Finset.range (n+1)).finite_toSet.image t).bddAbove
  refine ⟨s,fun k hk => ?_⟩
  obtain ⟨r,hr,hh⟩ := (F.spec (j,n,k) i).2
  have ht' := (hs (mem_image_of_mem t (Finset.mem_range.mpr hr))).trans hk
  exact (ht r).trans_le (add_le_add (hh _ (Nat.lt_succ_of_le ht')) le_rfl)

end Cuts

end Description

end Rates

end Attainable
end
