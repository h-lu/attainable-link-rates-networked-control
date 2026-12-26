module

public import RateReview.Proofs.Finite.Upper
public import RateReview.Proofs.Pricing

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


variable {α σ : Type} [Primcodable α] [Primcodable σ]

theorem re_exists {W : Type} [Denumerable W] {P : α × W → Prop} (h : ComputablePred P) :
    REPred (fun a => ∃ w, P (a,w)) := by
  let f (a : α) (i : ℕ) := if P (a,Denumerable.ofNat W i) then some () else none
  have hf : Computable₂ f := c_ite
    (preimage h (.pair .fst (.comp (.ofNat _) .snd))) (.const _) (.const _)
  apply (Partrec.rfindOpt hf).dom_re.of_eq
  intro a
  simp only [Nat.rfindOpt_dom,f]
  constructor
  · rintro ⟨n,u,hu⟩
    exact ⟨Denumerable.ofNat W n,by split at hu <;> simp_all⟩
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w,(),by simp [hw]⟩

variable {d : ℕ} {p : Plant} {j : Pricing d} {τ : Row} {h β : ℚ}

theorem pr_forall_fin {P : Fin d → α → Prop} (h : ∀ i, PrimrecPred (P i)) :
    PrimrecPred (fun a => ∀ i, P i a) := by
  induction d with
  | zero => exact (PR.propConst True).of_eq fun _ => by simp
  | succ d ih =>
    apply ((h 0).and (ih (P := fun i => P i.succ) fun i => h _)).of_eq
    intro a
    rw [Fin.forall_fin_succ]

theorem pr_vec {g : α → Fin d → σ} (h : ∀ i, Primrec fun a => g a i) : Primrec g :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := fun i a => g a i)).mpr h).swap

def get (i : Fin d) (x : Fin d → σ) := x i

@[fun_prop] theorem pr_get (i : Fin d) : Primrec (get (σ := σ) i) :=
  Primrec.fin_app.comp .id (.const i)

@[fun_prop] theorem pr_rat_le :
    PrimrecPred (fun z : Fraction × Fraction => (rat z.1 : ℝ) ≤ rat z.2) :=
  PrimrecPred.of_eq (p := fun z : Fraction × Fraction => rat z.1 ≤ rat z.2)
    pr_fraction_le fun _ => Rat.cast_le.symm

theorem pr_in_box (d : ℕ) (h : ℚ) : PrimrecPred (fun b : RatVec d => point b ∈ box d h) := by
  obtain ⟨q,rfl⟩ := fraction_surj h
  exact pr_forall_fin (P := fun i b => 0 ≤ point b i ∧ point b i ≤ (rat q : ℝ))
    fun i => (pr_nonneg.comp (Primrec.fin_app.comp .id (.const i))).and
      (pr_rat_le.comp ((Primrec.fin_app.comp .id (.const i)).pair (.const q)))

theorem pr_positive (d : ℕ) (β : ℚ) :
    PrimrecPred (fun b : RatVec d => PositiveBelow β (point b)) := by
  obtain ⟨q,rfl⟩ := fraction_surj β
  refine pr_forall_fin (P := fun i b => 0 < point b i ∧ point b i < (rat q : ℝ)) fun i => ?_
  have hi : Primrec (fun b : RatVec d => b i) := Primrec.fin_app.comp .id (.const i)
  exact ((pr_positiveF.comp hi).and (pr_fraction_le.comp (.const q) hi).not).of_eq
    fun _ => by simp [point,positiveF]

abbrev PrefixTest := List ℕ × ℕ × Fraction

def bounds (p : Plant) (j : Pricing d) (τ : Row) (z : RatVec d × PrefixTest) : Prop :=
  let l := z.2.1
  let n := z.2.2.1
  let r := z.2.2.2
  0 < n ∧ goodRadius τ r ∧ safeAtBound (p,l,n,r) ∧
    ∀ i, ¬ under (oneLog (mulF (get i z.1) (natF n))) (costCode (p,l) (j i,0,n))

theorem pr_bounds (p : Plant) (j : Pricing d) (τ : Row) : PrimrecPred (bounds p j τ) := by
  unfold bounds
  dsimp only
  refine PrimrecPred.and (by fun_prop) (PrimrecPred.and (by fun_prop)
    (PrimrecPred.and (by fun_prop) ?_))
  apply pr_forall_fin
  intro i
  fun_prop

theorem bounds_iff (hb : BinaryDesign p j) (b : RatVec d) :
    (∃ w, bounds p j τ (b,w)) ↔
      ∃ a ∈ means p τ, StrictlyBelow (extractRates p j a) (point b) := by
  have hp := hb.1
  constructor
  · rintro ⟨⟨l,n,r⟩,hn,hr,hs,H⟩
    refine ⟨_,⟨coded p (table l),rat r,n,coded_legal hp _,hr,hn,hs,rfl⟩,fun i => ?_⟩
    rw [extract_apply hb.2.2,average,div_lt_iff₀ (Nat.cast_pos.mpr hn),
      ← costCode_eq hp]
    simpa [under,not_le,get,point,selected] using H i
  · rintro ⟨_,⟨s,r,n,hl,hr,hn,hs,rfl⟩,H⟩
    obtain ⟨q,rfl⟩ := fraction_surj r
    have ha := agree_initial p n (serial s)
    refine ⟨⟨_,n,q⟩,hn,hr,(ha.safe hp _).mpr ((serial_safe hl _ _).mpr hs),fun i => ?_⟩
    have hi := H i
    rw [extract_apply hb.2.2,average,div_lt_iff₀ (Nat.cast_pos.mpr hn)] at hi
    have he := ha.costCode hp (selected hb.2.2 i) (a := 0) (n := n) (by omega)
    simp only [cost,blockCost,serial_time hl] at he
    simp only [blockCost,cost] at hi
    rw [← he] at hi
    simpa [under,not_le,get,point,selected,initial] using hi

theorem generated (hb : BinaryDesign p j) (τ : Row) (β : ℚ) :
    Generated β (tableEnvelope p j τ β) := by
  refine ⟨fun b => PositiveBelow β (point b) ∧ ∃ w, bounds p j τ (b,w),?_,
    fun _ h => h.1,?_⟩
  · have H := ((pr_positive d β).comp Primrec.fst).and (pr_bounds p j τ)
    exact (re_exists H.computablePred).of_eq fun _ => by simp only [exists_and_left]
  · unfold tableEnvelope
    congr 1
    ext x
    simp only [mem_ofPred_eq,bounds_iff hb]
    constructor
    · rintro ⟨b,rfl,hb,h⟩
      exact ⟨b,⟨hb,h⟩,rfl⟩
    · rintro ⟨b,⟨hb,h⟩,rfl⟩
      exact ⟨b,rfl,hb,h⟩

end Necessity

end Attainable
end
