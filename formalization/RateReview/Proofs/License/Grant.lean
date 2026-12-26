module

public import RateReview.Proofs.License.Closure

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace License
open Effective QE Grid Necessity Ledger Nat.Partrec

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {k n m : ℕ}

structure Grant (K : Set (Vec d)) where
  accept : RatVec d × ℕ → Prop
  pr : PrimrecPred accept
  iff : ∀ q, (∃ n, accept (q,n)) ↔ ∃ z ∈ K, StrictlyBelow z (point q)

theorem pr_below : PrimrecPred (fun z : RatVec d × RatVec d =>
    StrictlyBelow (point z.1) (point z.2)) := by
  apply pr_forall_fin (d := d) (α := RatVec d × RatVec d) (P := fun i z => point z.1 i < point z.2 i)
  intro i
  exact (pr_rat_le.comp (((pr_get i).comp .snd).pair ((pr_get i).comp .fst))).not.of_eq
    (fun _ => not_le)

theorem pr_le : PrimrecPred (fun z : RatVec d × RatVec d =>
    point z.1 ≤ point z.2) :=
  pr_forall_fin (d := d) (α := RatVec d × RatVec d) (P := fun i z => point z.1 i ≤ point z.2 i) fun i =>
    pr_rat_le.comp (((pr_get i).comp .fst).pair ((pr_get i).comp .snd))

theorem grant (hg : Generated β K) : Nonempty (Grant K) := by
  obtain ⟨B,hB,_,rfl⟩ := hg
  let S := {x | ∃ b, B b ∧ x = point b}
  obtain ⟨L,hL⟩ := enumerate (zero d) hB
  have hc : convexHull ℝ S ⊆ closure L.values := by
    apply convexHull_min _ L.convex
    rintro x ⟨q,hq,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (hL q).mp hq
    exact subset_closure (L.generated hi)
  let G (z : RatVec d × ℕ) := ∃ p ∈ L.derive (decode [] z.2),
    StrictlyBelow (point p) (point z.1)
  have hp : PrimrecPred G := PR.exists_mem
    (L.pr_derive.comp ((pr_decode _).comp .snd))
    (pr_below.comp (Primrec.snd.pair (.comp .fst .fst)))
  refine ⟨⟨G,hp,fun q => ?_⟩⟩
  constructor
  · rintro ⟨n,p,ha,hb⟩
    exact ⟨_,L.derived (envelope_convex S) (fun i h =>
      envelope_contains _ ⟨_,(hL _).mpr ⟨i,h,rfl⟩,rfl⟩) _ p ha,hb⟩
  rintro ⟨z,hz,he⟩
  obtain ⟨y,⟨w,hw,hl⟩,hy⟩ := below_of_closure hz he
  obtain ⟨_,⟨p,t,ht,rfl⟩,hp'⟩ := below_of_closure (hc hw)
    (show StrictlyBelow w (point q) from fun i => (hl i).trans_lt (hy i))
  exact ⟨Encodable.encode t,p,by simp [ht],hp'⟩

theorem Grant.inside (G : Grant K) (hu : IsUpperSet K) (hc : G.accept (q,n)) :
    point q ∈ interior K := by
  obtain ⟨z,hz,he⟩ := (G.iff q).mp ⟨n,hc⟩
  exact strict hu hz he

theorem Grant.complete (G : Grant K) (h : x ∈ K) (he : StrictlyBelow x (point q)) :
    ∃ n, G.accept (q,n) := (G.iff q).mpr ⟨x,h,he⟩

end License

end Attainable
end
