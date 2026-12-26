module

public import RateReview.Proofs.OrdinaryA

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Nat.Partrec

abbrev Candidate := Fraction × Code

def candidate (n : ℕ) := Denumerable.ofNat Candidate n
def threshold (p : Plant) (m : ℕ) := m + limit p m

def ready (p : Plant) (z : Code × ℕ × ℕ) :=
  finished z.1 (threshold p z.2.1,z.2.2)

def snap (p : Plant) (z : Code × ℕ × ℕ) :=
  snapshot z.1 (limit p z.2.1,z.2.2)

def safetyTest (p : Plant) (z : Candidate × ℕ × ℕ) :=
  ready p (z.1.2,z.2) ∧
    safeAtBound (p,snap p (z.1.2,z.2),z.2.1,z.1.1)

def eligible (p : Plant) (τ : Row) (u : Candidate) :=
  goodRadius τ u.1 ∧ ∀ m, ∃ s, safetyTest p (u,m,s)

@[fun_prop] theorem pr_candidate : Primrec candidate := Primrec.ofNat _

@[fun_prop] theorem pr_threshold : Primrec (fun t : Plant × ℕ => threshold t.1 t.2) := by
  unfold threshold
  fun_prop

@[fun_prop] theorem pr_snap : Primrec (fun t : Plant × Code × ℕ × ℕ => snap t.1 t.2) := by
  unfold snap
  fun_prop

@[fun_prop] theorem pr_ready :
    PrimrecPred (fun z : Plant × Code × ℕ × ℕ => ready z.1 z.2) := by
  unfold ready; fun_prop

@[fun_prop] theorem pr_safetyTest :
    PrimrecPred (fun z : Plant × Candidate × ℕ × ℕ => safetyTest z.1 z.2) := by
  unfold safetyTest; fun_prop

variable {p : Plant} {u : Candidate} {τ : Row} {c : Code} {m s : ℕ} {f : Stream}

theorem ready.mono (h : ready p (c,m,s)) {t : ℕ} (hst : s ≤ t) : ready p (c,m,t) :=
  finished.mono h le_rfl hst

theorem Computes.ready (h : Computes c f) (p : Plant) (m : ℕ) :
    ∀ᶠ s in atTop, Effective.ready p (c,m,s) :=
  h.eventually (threshold p m)

theorem Computes.snap (h : Computes c f) (hs : Effective.ready p (c,m,s)) :
    Effective.snap p (c,m,s) = initial f (limit p m) :=
  h.snapshot hs (Nat.le_add_left _ _)

theorem Computes.safety (h : Computes u.2 f) (hp : Valid p) (hs : Effective.ready p (u.2,m,s)) :
    safetyTest p (u,m,s) ↔ SafeThrough p (coded p f) (rat u.1) m := by
  rw [safetyTest,and_iff_right hs,safeAtBound,h.snap hs,(agree_initial p m f).safe hp]

theorem eligible_iff (hp : Valid p) :
    eligible p τ u ↔
    goodRadius τ u.1 ∧ ∃ f, Computes u.2 f ∧ SafeAt p (coded p f) (rat u.1) := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨f,hf⟩ := finished_total (c := u.2) (fun m => by
      obtain ⟨s,hs,_⟩ := h m
      exact ⟨s,finished.mono hs (Nat.le_add_right _ _) le_rfl⟩)
    refine ⟨f,hf,coded_legal hp f,fun m => ?_⟩
    obtain ⟨s,hs⟩ := h m
    exact (hf.safety (u := u) hp hs.1).mp hs
  · rintro ⟨f,hf,hs⟩ m
    obtain ⟨s,ht⟩ := (hf.ready p m).exists
    exact ⟨s,(hf.safety (u := u) hp ht).mpr (hs.2 m)⟩

theorem eligible_pi2 (p : Plant) (τ : Row) : Pi2 (fun j => eligible p τ (candidate j)) := by
  let T (z : ℕ × ℕ × ℕ) :=
    goodRadius τ (candidate z.1).1 ∧ safetyTest p (candidate z.1,z.2)
  have hT : PrimrecPred T := by unfold T; fun_prop
  refine ⟨T,hT.computablePred,fun j => ?_⟩
  simp [T,eligible,exists_and_left,forall_and]

theorem candidate_of_safe {s : Protocol p} (hp : Valid p) (hs : Safe p τ s)
    (ha : Algorithmic s) : ∃ u, eligible p τ u ∧ Computes u.2 (serial s) := by
  obtain ⟨q,hq,hs⟩ := hs.rational
  obtain ⟨r,rfl⟩ := fraction_surj q
  obtain ⟨d,hd⟩ := (computes_iff _).mp (serial_computable ha)
  exact ⟨(r,d),(eligible_iff hp).mpr ⟨hq,_,hd,coded_legal hp _,
    fun n => (serial_safe hs.1 _ _).mpr (hs.2 n)⟩,hd⟩

end Effective

end Attainable
end
