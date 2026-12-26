module

public import RateReview.Proofs.Eligibility

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Nat.Partrec

def boundCheck (i : ℕ) (z : Code × ℕ × ℕ × ℕ) :=
  let t := z.2.2.2.unpair.1
  let s := z.2.2.2.unpair.2
  ¬ready (plantPart i) (z.1,t,s) ∨
    windowTest i (z.2.1,z.2.2.1,t,snap (plantPart i) (z.1,t,s))

def matrixC (τ : Row) (z : ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let i := z.1
  let u := candidate z.2.1
  let k := z.2.2.1
  let ms := z.2.2.2.1.unpair
  Input i ∧ goodRadius τ u.1 ∧ safetyTest (plantPart i) (u,k,ms.2) ∧
    boundCheck i (u.2,k,ms.1,z.2.2.2.2)

@[fun_prop] theorem pr_boundCheck :
    PrimrecPred (fun z : ℕ × Code × ℕ × ℕ × ℕ => boundCheck z.1 z.2) := by
  unfold boundCheck; fun_prop

theorem pr_matrixC (τ : Row) : PrimrecPred (matrixC τ) := by
  unfold matrixC; fun_prop

theorem boundCheck_iff {i : ℕ} (hi : Input i) {c : Code} {f : Stream} (hf : Computes c f)
    (k m : ℕ) :
    (∀ d, boundCheck i (c,k,m,d)) ↔
      AtPrecision (coded (plantPart i) f) (inputRate i) k m := by
  constructor
  · intro h
    have hh (t : ℕ) :
        windowTest i (k,m,t,initial f (limit (plantPart i) t)) := by
      obtain ⟨s,hs⟩ := (hf.ready (plantPart i) t).exists
      have hd := h (Nat.pair t s)
      simp only [boundCheck,Nat.unpair_pair,hs,not_true,false_or,hf.snap hs] at hd
      exact hd
    have he := fun t => (windowTest_iff hi (agree_initial _ t f)).mp (hh t)
    exact ⟨(he 0).1,fun e a n hn => (he (a+n)).2 e a n hn le_rfl⟩
  · intro h d
    dsimp only [boundCheck]
    apply or_iff_not_imp_left.mpr
    intro h'
    rw [hf.snap (not_not.mp h')]
    exact (windowTest_iff hi (agree_initial _ _ _)).mpr
      ⟨h.1,fun e a n hn _ => h.2 e a n hn⟩

theorem ordinary_C (τ : Row) : OrdinaryUpper τ .C := by
  refine ⟨matrixC τ,(pr_matrixC τ).computablePred,fun i => ?_⟩
  constructor
  · rintro ⟨hi,s,hs,hm,ha⟩
    obtain ⟨u,hu,hf⟩ := candidate_of_safe hi.1 hs ha
    refine ⟨Encodable.encode u,fun k => ?_⟩
    obtain ⟨t,ht⟩ := hu.2 k
    obtain ⟨m,hk⟩ := precision_of_meets (coded_legal hi.1 _) ((serial_meets hs.legal _).mpr hm) k
    refine ⟨Nat.pair m t,fun d => ?_⟩
    simp only [matrixC,candidate,Denumerable.ofNat_encode,Nat.unpair_pair]
    exact ⟨hi,hu.1,ht,(boundCheck_iff hi hf _ _).mpr hk d⟩
  · rintro ⟨j,h⟩
    obtain ⟨b,hb⟩ := h 0
    have hi := (hb 0).1
    have hu : eligible (plantPart i) τ (candidate j) :=
      ⟨(hb 0).2.1,fun k => by
        obtain ⟨a,ha⟩ := h k
        exact ⟨a.unpair.2,(ha 0).2.2.1⟩⟩
    obtain ⟨hr,f,hf,hs⟩ := (eligible_iff hi.1).mp hu
    have hk (k : ℕ) : ∃ m, AtPrecision (coded (plantPart i) f) (inputRate i) k m := by
      obtain ⟨a,ha⟩ := h k
      exact ⟨a.unpair.1,(boundCheck_iff hi hf _ _).mp fun d => (ha d).2.2.2⟩
    choose N hN using hk
    exact ⟨hi,_,⟨_,hr,hs⟩,meets_of_modulus hs.1 hi.2.2 (N := N) (fun k _ => hN k),
      coded_computable _ hf.computable⟩

end Effective

end Attainable
end
