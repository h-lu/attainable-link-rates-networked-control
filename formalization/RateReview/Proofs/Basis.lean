module

public import RateReview.Proofs.Minimum

/-! Finite minimal bases in the full budget space, including the edgeless graph.
All protocols of a given kind are considered before taking the minimal antichain. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable


namespace Burst

variable {p : Plant} {τ : Row} {X : Kind} {P : ℕ} {B : ℝ} {c : LogCode}

theorem bucket_mono {s : Protocol p} {x y : Budget p}
    (h : Bucket s x B) (hle : x ≤ y) : Bucket s y B := by
  intro e a n hn
  exact (h e a n hn).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hle e) (Nat.cast_nonneg _)) _)

theorem burst_upper (p : Plant) (τ : Row) (X : Kind) (b : Excess) :
    IsUpperSet (burstRegion p τ X b) := by
  rintro x y h ⟨s,B,hB,⟨hs,hm,hk⟩,hb⟩
  exact ⟨s,B,hB,⟨hs,hm.mono h,hk.mono h⟩,bucket_mono hb h⟩

/-- Vectors of minima, obtained before imposing any external rate. -/
def floors (p : Plant) (τ : Row) (X : Kind) (B : ℝ) : Set (Budget p) :=
  {x | ∃ s, Safe p τ s ∧ OfKind X s x ∧ x = floorVector s B}

theorem region_eq_upward (hB : 0 ≤ logValue c) :
    burstRegion p τ X (.fixed c) = upward (floors p τ X (logValue c)) := by
  ext r
  constructor
  · rintro ⟨s,B,⟨_,hb⟩,⟨hs,hm,hk⟩,hw⟩
    change B = logValue c at hb
    subst B
    have hle := (floorVector_le hs.legal hB).mpr ⟨hm.1,hw⟩
    refine ⟨_,⟨s,hs,?_,rfl⟩,hle⟩
    cases X with
    | A => trivial
    | C | S => exact hk
    | D =>
      have hx := ((floorVector_le (r := floorVector s (logValue c)) hs.legal hB).mp le_rfl).2
      exact hx.computable_kind hk.1
  · rintro ⟨x,⟨s,hs,hk,rfl⟩,hle⟩
    obtain ⟨hr,hb⟩ := (floorVector_le hs.legal hB).mp hle
    exact ⟨s,logValue c,⟨hB,rfl⟩,⟨hs,hb.meets hs.legal hr,hk.mono hle⟩,hb⟩

theorem finite_minima {S : Set (Budget p)} (h : S.IsPWO) :
    {x | Minimal (· ∈ S) x}.Finite := by
  have hsub : {x | Minimal (· ∈ S) x} ⊆ S := fun _ hx => hx.1
  have ha : IsAntichain (· ≤ ·) {x | Minimal (· ∈ S) x} := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  exact ha.finite_of_partiallyWellOrderedOn (h.mono hsub)

theorem code_row {x : Budget p} (h : ∀ e, Coded P B (x e)) :
    ∃ l : List BaseEntry, l.length = p.links.length ∧ (∀ c ∈ l, EntryOK P c) ∧
      baseVector p B l = x := by
  choose f hf he using h
  refine ⟨List.ofFn f,List.length_ofFn,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hf i
  · funext e
    change value B ((List.ofFn f).getD e.val ((0,0),[])) = x e
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    exact he e

theorem basis_of_pwo {S : Set (Budget p)} (h : S.IsPWO)
    (hc : ∀ x ∈ S, ∀ e, Coded P B (x e)) :
    ∃ F, IsBasis p P B (upward S) F := by
  let T := {x | Minimal (· ∈ S) x}
  have ht : T.Finite := finite_minima h
  let := ht.fintype
  choose f hl hv he using fun x : T => code_row (hc _ x.property.1)
  let F := Finset.univ.toList.map f
  have hF (l : List BaseEntry) : l ∈ F ↔ ∃ x, f x = l := by simp [F]
  refine ⟨F,?_,?_,?_⟩
  · intro row hrow
    obtain ⟨x,rfl⟩ := (hF _).mp hrow
    exact ⟨hl x,hv x⟩
  · ext r
    constructor
    · rintro ⟨x,hx,hxr⟩
      obtain ⟨y,hyx,hy⟩ := h.exists_le_minimal hx
      let z : T := ⟨y,hy⟩
      exact ⟨y,⟨f z,(hF _).mpr ⟨z,rfl⟩,(he z).symm⟩,hyx.trans hxr⟩
    · rintro ⟨_,⟨row,hr,rfl⟩,hxr⟩
      obtain ⟨x,rfl⟩ := (hF _).mp hr
      rw [he] at hxr
      exact ⟨_,x.property.1,hxr⟩
  · intro row hrow y hy hle
    obtain ⟨x,rfl⟩ := (hF _).mp hrow
    obtain ⟨z,hz,hzy⟩ := hy
    rw [he] at hle ⊢
    exact le_antisymm hle ((x.property.2 hz (hzy.trans hle)).trans hzy)

theorem small_basis (hp : CommonPeak p P) (hB : 0 ≤ logValue c) (hg : logValue c < gap P)
    (τ : Row) (X : Kind) :
    ∃ F, IsBasis p P (logValue c) (burstRegion p τ X (.fixed c)) F := by
  rw [region_eq_upward hB]
  let S := spectrum P (logValue c) (cells (logValue c) (gap P))
  have h : SpectrumOK P (logValue c) S := spectrum_ok _ _ _
  have hx : ∀ x ∈ floors p τ X (logValue c), ∀ e, x e ∈ S := by
    rintro _ ⟨s,hs,_,rfl⟩ e
    exact floorVector_mem hs.legal hp hB hg e
  refine basis_of_pwo ?_ fun x h' e => h.coded _ (hx x h' e)
  exact (IsPWO.pi (fun _ : Edge p => h.pwo)).mono fun x h' e _ => hx x h' e

theorem basis_iff {U : Set (Budget p)} {F : BasisCode} (h : IsBasis p P B U F)
    {x : Budget p} : x ∈ U ↔ ∃ row ∈ F, baseVector p B row ≤ x := by
  rw [h.2.1]
  constructor
  · rintro ⟨_,⟨row,hr,rfl⟩,hx⟩; exact ⟨row,hr,hx⟩
  · rintro ⟨row,hr,hx⟩; exact ⟨_,⟨row,hr,rfl⟩,hx⟩

theorem basis_closed {U : Set (Budget p)} {F : BasisCode} (h : IsBasis p P B U F) :
    IsClosed U := by
  have he : U = ⋃ row ∈ F, Ici (baseVector p B row) := by
    ext x
    simpa only [mem_iUnion,mem_Ici,exists_prop] using (basis_iff h (x := x))
  rw [he]
  exact F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Ici

end Burst

end Attainable
end
