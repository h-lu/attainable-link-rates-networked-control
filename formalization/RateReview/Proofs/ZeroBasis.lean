module

public import RateReview.Proofs.TableDecision

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def costLe (p : Plant) (z : List ℕ × List ℕ) : Prop :=
  ∀ i ∈ List.range p.links.length, timeAt p (z.1,i,0) ≤ timeAt p (z.2,i,0)

def minimalTable (τ : Row) (p : Plant) (l : List ℕ) :=
  ∀ k ∈ firstTables τ p, ¬costLe p (k,l) ∨ costLe p (l,k)

def letterEntry (k : ℕ) : BaseEntry := ((0,0),[((1,0),k-1)])
def firstRow (p : Plant) (l : List ℕ) :=
  (List.range p.links.length).map fun i => letterEntry (timeAt p (l,i,0))

def zeroBasis (τ : Row) (p : Plant) : BasisCode :=
  (firstTables τ p).flatMap fun l => if minimalTable τ p l then [firstRow p l] else []

@[fun_prop] theorem pr_costLe :
    PrimrecPred (fun z : Plant × List ℕ × List ℕ => costLe z.1 z.2) := by
  unfold costLe; fun_prop

@[fun_prop] theorem pr_minimalTable (τ : Row) :
    PrimrecPred (fun z : Plant × List ℕ => minimalTable τ z.1 z.2) := by
  unfold minimalTable; fun_prop

@[fun_prop] theorem pr_letterEntry : Primrec letterEntry := by
  unfold letterEntry
  fun_prop

@[fun_prop] theorem pr_firstRow : Primrec (fun t : Plant × List ℕ => firstRow t.1 t.2) := by
  unfold firstRow
  fun_prop

@[fun_prop] theorem pr_zeroBasis (τ : Row) : Primrec (zeroBasis τ) := by
  unfold zeroBasis; fun_prop

variable {p : Plant} {τ : Row} {P : ℕ}

theorem costLe_iff (hp : Valid p) (l k : List ℕ) :
    costLe p (l,k) ↔ firstCost p l ≤ firstCost p k := by
  apply forall_range
  intro e
  have hl := (coded_legal hp (table l)).1 e 0
  have hk := (coded_legal hp (table k)).1 e 0
  rw [time_eq,time_eq,firstCost,firstCost,cost,cost,Real.logb_le_logb (by norm_num)
    (Nat.cast_pos.mpr hl.1) (Nat.cast_pos.mpr hk.1),Nat.cast_le]

theorem firstRow_eq (hp : Valid p) (l : List ℕ) :
    baseVector p 0 (firstRow p l) = firstCost p l := by
  funext e
  unfold baseVector firstRow
  rw [get_range _ _ _ e.isLt,time_eq]
  have hk := (coded_legal hp (table l)).1 e 0
  have he : (((coded p (table l)).clock e 0 - 1 : ℕ) : ℝ) + 1 =
      ((coded p (table l)).clock e 0 : ℝ) := by
    rw [← Nat.cast_add_one,Nat.sub_add_cancel hk.1]
  simp [letterEntry,rat,firstCost,logValue,cost,he]

theorem firstRow_ok (hp : Valid p) (hP : CommonPeak p P) (l : List ℕ) :
    (firstRow p l).length = p.links.length ∧
      ∀ c ∈ firstRow p l, ∀ t ∈ c.2, t.2+1 ≤ P := by
  refine ⟨by simp [firstRow],?_⟩
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  let e : Edge p := ⟨i,List.mem_range.mp hi⟩
  have h := (coded_legal hp (table l)).1 e 0
  rw [hP.2] at h
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact (Nat.sub_add_cancel h.1).le.trans h.2

theorem minimal_iff (hp : Valid p) {l : List ℕ} (hl : l ∈ firstTables τ p) :
    minimalTable τ p l ↔ Minimal (· ∈ generators τ p) (firstCost p l) := by
  constructor
  · intro h
    refine ⟨⟨l,hl,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩ hle
    exact (costLe_iff hp l k).mp ((h k hk).resolve_left (not_not.mpr
      ((costLe_iff hp k l).mpr hle)))
  · intro h k hk
    rw [costLe_iff hp,costLe_iff hp,← imp_iff_not_or]
    exact h.2 ⟨k,hk,rfl⟩

theorem generator_pwo (τ : Row) (p : Plant) : (generators τ p).IsPWO := by
  apply Set.Finite.isPWO
  apply ((firstTables τ p).finite_toSet.image (firstCost p)).subset
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨l,hl,rfl⟩

theorem zeroBasis_mem {row : List BaseEntry} :
    row ∈ zeroBasis τ p ↔
    ∃ l ∈ firstTables τ p, minimalTable τ p l ∧ row = firstRow p l := by
  rw [zeroBasis,List.mem_flatMap]
  apply exists_congr
  intro l
  by_cases h : minimalTable τ p l <;> simp [h]

theorem zeroBasis_spec (hp : Valid p) (hP : CommonPeak p P) (τ : Row) (X : Kind) :
    IsBasis p P 0 (burstRegion p τ X (.fixed [])) (zeroBasis τ p) := by
  rw [zero_generators hp]
  refine ⟨?_,?_,?_⟩
  · intro row hrow
    obtain ⟨l,_,_,rfl⟩ := zeroBasis_mem.mp hrow
    exact firstRow_ok hp hP l
  · ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      obtain ⟨z,hzy,hz⟩ := (generator_pwo τ p).exists_le_minimal hy
      obtain ⟨l,hl,rfl⟩ := hz.1
      refine ⟨_,⟨firstRow p l,zeroBasis_mem.mpr ⟨l,hl,(minimal_iff hp hl).mpr hz,rfl⟩,
        (firstRow_eq hp l).symm⟩,hzy.trans hyx⟩
    · rintro ⟨_,⟨row,hrow,rfl⟩,hx⟩
      obtain ⟨l,hl,_,rfl⟩ := zeroBasis_mem.mp hrow
      rw [firstRow_eq hp] at hx
      exact ⟨_,⟨l,hl,rfl⟩,hx⟩
  · intro row hrow y hy hle
    obtain ⟨l,hl,hm,rfl⟩ := zeroBasis_mem.mp hrow
    obtain ⟨z,hz,hzy⟩ := hy
    rw [firstRow_eq hp] at hle ⊢
    exact le_antisymm hle ((((minimal_iff hp hl).mp hm).2 hz (hzy.trans hle)).trans hzy)


@[fun_prop] theorem pr_accept :
    PrimrecPred (fun z : BasisCode × QueryData => accepts z.1 z.2) := pr_accepts

theorem pr_zero_decision (τ : Row) (X : Kind) :
    PrimrecPred (fun n => Input n ∧ (∃ P, CommonPeak (plantPart n) P) ∧
      inputRate n ∈ burstRegion (plantPart n) τ X (.fixed [])) := by
  have h : PrimrecPred (fun n => Input n ∧ hasPeak (plantPart n) ∧
      accepts (zeroBasis τ (plantPart n))
        ((plantPart n).links.length,[],pricePart n)) :=
    pr_input.and ((pr_hasPeak.comp pr_plantPart).and (PrimrecRel.comp pr_accepts
      ((pr_zeroBasis τ).comp pr_plantPart)
      (pr_input_size.pair ((Primrec.const []).pair pr_pricePart))))
  apply h.of_eq
  intro n
  refine and_congr_right fun hn => and_congr_right fun hP => ?_
  obtain ⟨P,hP⟩ := hP
  have hb := zeroBasis_spec hn.1 hP τ X
  rw [← Burst.log_nil] at hb
  exact (accepts_iff hb _).trans (and_iff_right
    (show LegalPrices (plantPart n) (pricePart n) from hn.2))

end Effective

theorem zero_bases : ZeroBases := by
  intro τ X
  exact ⟨fun z => Effective.zeroBasis τ (readPlant z.2),
    (Effective.pr_zeroBasis τ).to_comp.comp (Effective.pr_readPlant.to_comp.comp .snd),
    fun _ _ hp hP => Effective.zeroBasis_spec hp hP τ X⟩

theorem zero_decision : ZeroDecision :=
  fun τ X => (Effective.pr_zero_decision τ X).computablePred
end Attainable
end

