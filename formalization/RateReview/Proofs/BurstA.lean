module

public import RateReview.Proofs.CapTree

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def domain (P : ℕ) (n : ℕ) : Prop := Input n ∧ CommonPeak (plantPart n) P

def burstYes (τ : Row) (X : Kind) (b : Excess) (n : ℕ) : Prop :=
  inputRate n ∈ burstRegion (plantPart n) τ X b

def BurstUpper (τ : Row) (X : Kind) (b : Excess) (P : ℕ) :=
  burstLevel b τ X (fun n => domain P n ∧ burstYes τ X b n)

def capData (n : ℕ) (rc : Fraction × LogCode) : BoundData :=
  (plantPart n,pricePart n,rc)

def capGuess (n : ℕ) := Denumerable.ofNat (Fraction × LogCode) n

@[fun_prop] theorem pr_domain (P : ℕ) : PrimrecPred (domain P) :=
  pr_input.and (pr_commonPeak.comp (pr_plantPart.pair (.const _)))

@[fun_prop] theorem pr_capData :
    Primrec (fun t : ℕ × Fraction × LogCode => capData t.1 t.2) := by
  unfold capData; fun_prop

@[fun_prop] theorem pr_capGuess : Primrec capGuess := Primrec.ofNat _

theorem burst_witness {n : ℕ} {τ : Row} {X : Kind} {b : Excess} (h : burstYes τ X b n) :
    ∃ (rc : Fraction × LogCode) (s : Protocol (plantPart n)),
      goodRadius τ rc.1 ∧ allowedCode b rc.2 ∧ SafeAt (plantPart n) s (rat rc.1) ∧
      OfKind X s (inputRate n) ∧ Bucket s (inputRate n) (logValue rc.2) := by
  obtain ⟨s,B,hB,⟨hs,_,hk⟩,hb⟩ := h
  obtain ⟨c,hc,hb⟩ := chooseBound hB hb
  obtain ⟨q,hq,hs⟩ := hs.rational
  obtain ⟨r,rfl⟩ := fraction_surj q
  exact ⟨(r,c),s,hq,hc,hs,hk,hb⟩

theorem burst_of_witness {n : ℕ} {τ : Row} {X : Kind} {b : Excess}
    (hn : Input n) {r : Fraction} {c : LogCode} {s : Protocol (plantPart n)}
    (hr : goodRadius τ r) (hc : allowedCode b c) (hs : SafeAt (plantPart n) s (rat r))
    (hk : OfKind X s (inputRate n)) (hb : Bucket s (inputRate n) (logValue c)) :
    burstYes τ X b n :=
  ⟨s,_,hc,⟨⟨_,hr,hs⟩,hb.meets hs.1 hn.2.2,hk⟩,hb⟩

theorem burst_A_fixed (P : ℕ) (c : LogCode) : BurstUpper .base .A (.fixed c) P := by
  let T (t : ℕ × ℕ) := domain P t.1 ∧ allowedCode (.fixed c) c ∧
    capLevel (capData t.1 ((1,0),c)) t.2
  have hT : PrimrecPred T := by unfold T; fun_prop
  refine ⟨T,hT.computablePred,fun n => ?_⟩
  simp only [T,forall_and,forall_const]
  constructor
  · rintro ⟨hn,s,B,hB,⟨⟨r,hr,hs⟩,_,_⟩,hb⟩
    have hr' : r = rat (1,0) := by simpa [rat] using (show r = 1 from hr)
    have he : B = logValue c := hB.2
    subst B
    rw [hr'] at hs
    exact ⟨hn,hB,(capLevels_iff hn.1.1).mpr ⟨s,hs,hb⟩⟩
  · rintro ⟨hn,hB,h⟩
    obtain ⟨s,hs,hb⟩ := (capLevels_iff (b := pricePart n) (r := (1,0)) (c := c)
      hn.1.1).mp h
    exact ⟨hn,burst_of_witness hn.1 (by simp [goodRadius,Radius,rat]) hB hs trivial hb⟩

theorem burst_A_sigma (P : ℕ) (τ : Row) (b : Excess) :
    Sigma2 (fun n => domain P n ∧ burstYes τ .A b n) := by
  let T (t : ℕ × ℕ × ℕ) :=
    domain P t.1 ∧ goodRadius τ (capGuess t.2.1).1 ∧ allowedCode b (capGuess t.2.1).2 ∧
      capLevel (capData t.1 (capGuess t.2.1)) t.2.2
  have hT : PrimrecPred T := by unfold T; fun_prop
  refine ⟨T,hT.computablePred,fun n => ?_⟩
  simp only [T,forall_and,forall_const]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨⟨r,c⟩,s,hr,hc,hs,_,hb⟩ := burst_witness h
    refine ⟨Encodable.encode (r,c),hn,?_⟩
    rw [capGuess,Denumerable.ofNat_encode]
    exact ⟨hr,hc,(capLevels_iff hn.1.1).mpr ⟨s,hs,hb⟩⟩
  · rintro ⟨m,hn,hr,hc,h⟩
    obtain ⟨s,hs,hb⟩ := (capLevels_iff (b := pricePart n) (r := (capGuess m).1)
      (c := (capGuess m).2) hn.1.1).mp h
    exact ⟨hn,burst_of_witness hn.1 hr hc hs trivial hb⟩

theorem burst_A (P : ℕ) (τ : Row) (b : Excess) : BurstUpper τ .A b P := by
  cases τ <;> cases b
  · exact burst_A_fixed _ _
  all_goals exact burst_A_sigma _ _ _

end Effective

end Attainable
end
