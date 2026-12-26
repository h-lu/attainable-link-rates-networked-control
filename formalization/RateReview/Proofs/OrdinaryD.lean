module

public import RateReview.Proofs.OrdinaryC

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Nat.Partrec

abbrev DProgram := Candidate × Code

def readDProgram (n : ℕ) := Denumerable.ofNat DProgram n
def certified (c : Code) (z : ℕ × ℕ) :=
  finished c (z.1+1,z.2) ∧ ∀ k < z.1+1, k = 0 ∨ 1 ≤ answer c (z.2,k)
def eligibleD (p : Plant) (τ : Row) (u : DProgram) :=
  eligible p τ u.1 ∧ ∀ m, ∃ s, certified u.2 (m,s)

def matrixD (τ : Row) (z : ℕ × ℕ × ℕ × ℕ) :=
  let i := z.1
  let p := plantPart i
  let u := readDProgram z.2.1
  let m := z.2.2.1
  let s := z.2.2.2
  Input i ∧ goodRadius τ u.1.1 ∧ safetyTest p (u.1,m,s) ∧ certified u.2 (m,s) ∧
    requireWindows i (m,snap p (u.1.2,m,s),snapshot u.2 (m+1,s))

@[fun_prop] theorem pr_readDProgram : Primrec readDProgram := Primrec.ofNat _

@[fun_prop] theorem pr_certified :
    PrimrecPred (fun t : Code × ℕ × ℕ => certified t.1 t.2) := by
  unfold certified; fun_prop

theorem pr_matrixD (τ : Row) : PrimrecPred (matrixD τ) := by unfold matrixD; fun_prop

variable {c : Code} {N : Stream}

theorem Computes.certified (hN : Computes c N) (h : ∀ k, 1 ≤ k → 1 ≤ N k)
    {m s : ℕ} (hs : finished c (m+1,s)) : Effective.certified c (m,s) := by
  refine ⟨hs,fun k hk => ?_⟩
  by_cases he : k = 0
  · exact Or.inl he
  right
  change 1 ≤ Effective.answer c (s,k)
  rw [hN.answer hs hk]
  exact h k (by omega)

theorem certified_iff (c : Code) :
    (∀ m, ∃ s, certified c (m,s)) ↔ ∃ N, Computes c N ∧ ∀ k, 1 ≤ k → 1 ≤ N k := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := finished_total (c := c) (fun m => by
      obtain ⟨s,hs,_⟩ := h m
      exact ⟨s,finished.mono hs (Nat.le_succ m) le_rfl⟩)
    refine ⟨N,hN,fun k hk => ?_⟩
    obtain ⟨s,hs,h⟩ := h k
    rw [← hN.answer hs (Nat.lt_succ_self k)]
    exact (h k (Nat.lt_succ_self k)).resolve_left (by omega)
  · rintro ⟨N,hN,h⟩ m
    obtain ⟨s,hs⟩ := (hN.eventually (m+1)).exists
    exact ⟨s,hN.certified h hs⟩

theorem ordinary_D (τ : Row) : OrdinaryUpper τ .D := by
  refine ⟨matrixD τ,(pr_matrixD τ).computablePred,fun i => ?_⟩
  constructor
  · rintro ⟨hi,s,hs,hm,ha,N,hN,hw⟩
    obtain ⟨q,hq,h⟩ := hs.rational
    obtain ⟨r,rfl⟩ := fraction_surj q
    obtain ⟨c,hc⟩ := (computes_iff _).mp (serial_computable ha)
    obtain ⟨d,hd⟩ := (computes_iff _).mp hN
    refine ⟨Encodable.encode ((r,c),d),fun m => ?_⟩
    obtain ⟨t,ht,ht'⟩ := ((hc.ready (plantPart i) m).and (hd.eventually (m+1))).exists
    refine ⟨t,?_⟩
    simp only [matrixD,readDProgram,Denumerable.ofNat_encode]
    refine ⟨hi,hq,(hc.safety (u := (r,c)) hi.1 ht).mpr ((serial_safe h.1 _ _).mpr (h.2 m)),
      hd.certified (fun k hk => (hw k hk).1) ht',?_⟩
    rw [hc.snap ht,hd.snapshot ht' le_rfl]
    exact (windows_iff hi).mpr ((serial_modulus h.1 _ _).mpr hw) m
  · rintro ⟨j,h⟩
    let u := readDProgram j
    obtain ⟨_,hi,hr,_⟩ := h 0
    have hu : eligible (plantPart i) τ u.1 := by
      refine ⟨hr,fun m => ?_⟩
      obtain ⟨s,_,_,hs,_⟩ := h m
      exact ⟨s,hs⟩
    obtain ⟨_,f,hf,hs⟩ := (eligible_iff hi.1).mp hu
    obtain ⟨N,hN,_⟩ := (certified_iff u.2).mp fun m => by
      obtain ⟨s,_,_,_,hc,_⟩ := h m
      exact ⟨s,hc⟩
    have hw : WindowBound (coded (plantPart i) f) (inputRate i) N := by
      apply (windows_iff hi).mp
      intro m
      obtain ⟨s,_,_,hs,hc,hw⟩ := h m
      rw [← hf.snap (m := m) (s := s) hs.1,← hN.snapshot (k := s) (n := m+1) hc.1 le_rfl]
      exact hw
    exact ⟨hi,_,⟨_,hr,hs⟩,meets_of_modulus hs.1 hi.2.2 hw,
      coded_computable _ hf.computable,N,hN.computable,hw⟩

end Effective

end Attainable
end
