module

public import RateReview.Proofs.Algorithms

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


open Nat.Partrec

def Computes (c : Code) (f : Stream) := ∀ i, f i ∈ c.eval i
def finished (c : Code) (z : ℕ × ℕ) :=
  ∀ i < z.1, (Code.evaln z.2 c i).isSome = true
def answer (c : Code) (z : ℕ × ℕ) := (Code.evaln z.1 c z.2).getD 0
def snapshot (c : Code) (z : ℕ × ℕ) := initial (fun i => answer c (z.2,i)) z.1

@[fun_prop] theorem pr_run :
    Primrec (fun z : ℕ × Code × ℕ => Code.evaln z.1 z.2.1 z.2.2) :=
  Code.primrec_evaln.comp ((Primrec.fst.pair (.comp .fst .snd)).pair (.comp .snd .snd))

@[fun_prop] theorem pr_finished : PrimrecPred (fun t : Code × ℕ × ℕ => finished t.1 t.2) := by
  unfold finished; fun_prop

@[fun_prop] theorem pr_answer : Primrec (fun t : Code × ℕ × ℕ => answer t.1 t.2) := by
  unfold answer
  fun_prop

@[fun_prop] theorem pr_snapshot : Primrec (fun t : Code × ℕ × ℕ => snapshot t.1 t.2) := by
  unfold snapshot
  fun_prop


variable {c : Code} {f : Stream} {n k i : ℕ}

theorem computes_iff (f : Stream) : Computable f ↔ ∃ c, Computes c f := by
  rw [Computable,Partrec.nat_iff,Code.exists_code]
  apply exists_congr
  intro c
  exact ⟨fun he i => Part.eq_some_iff.mp (congrFun he i),
    fun h => funext fun i => Part.eq_some_iff.mpr (h i)⟩

theorem Computes.computable (h : Computes c f) : Computable f := (computes_iff _).mpr ⟨c,h⟩

theorem finished.mono (h : finished c (n,k)) {m l : ℕ} (hm : m ≤ n) (hl : k ≤ l) :
    finished c (m,l) := by
  intro i hi
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h i (hi.trans_le hm))
  exact Option.isSome_iff_exists.mpr ⟨a,Code.evaln_mono hl ha⟩

theorem Computes.eventually (h : Computes c f) (n : ℕ) : ∀ᶠ k in atTop, finished c (n,k) := by
  have h' : ∀ᶠ k in atTop, ∀ i ∈ Finset.range n, f i ∈ Code.evaln k c i := by
    apply (eventually_all_finset _).mpr
    intro i _
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp (h i)
    exact (eventually_ge_atTop k).mono fun _ hle => Code.evaln_mono hle hk
  exact h'.mono fun k hk i hi => Option.isSome_iff_exists.mpr ⟨f i,hk i (Finset.mem_range.mpr hi)⟩

theorem Computes.answer (h : Computes c f) (hk : finished c (n,k)) (hi : i < n) :
    Effective.answer c (k,i) = f i := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (hk i hi)
  change Code.evaln k c i = some a at ha
  simp only [Effective.answer,ha,Option.getD_some]
  exact Part.mem_unique (Code.evaln_sound ha) (h i)

theorem Computes.snapshot (h : Computes c f) (hk : finished c (n,k)) {m : ℕ} (hm : m ≤ n) :
    Effective.snapshot c (m,k) = initial f m :=
  initial_congr fun _ hi => h.answer hk (hi.trans_le hm)

theorem finished_total (h : ∀ n, ∃ k, finished c (n,k)) : ∃ f, Computes c f := by
  have ht (i : ℕ) : ∃ a, a ∈ c.eval i := by
    obtain ⟨k,hk⟩ := h (i+1)
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (hk i (Nat.lt_succ_self i))
    exact ⟨a,Code.evaln_sound (k := k) ha⟩
  exact Classical.axiomOfChoice ht

def validate (u : ℕ → ℕ) (T : ℕ → List ℕ → Prop) (c : Code) (m s : ℕ) : Prop :=
  finished c (m+u m,s) ∧ T m (snapshot c (u m,s))

theorem validate_iff (u : ℕ → ℕ) (T : ℕ → List ℕ → Prop) :
    (∀ m, ∃ s, validate u T c m s) ↔
      ∃ f, Computes c f ∧ ∀ m, T m (initial f (u m)) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := finished_total (c := c) (fun n => by
      obtain ⟨s,hs,_⟩ := h n
      exact ⟨s,hs.mono (Nat.le_add_right _ _) le_rfl⟩)
    refine ⟨f,hf,fun m => ?_⟩
    obtain ⟨s,hs,ht⟩ := h m
    rw [hf.snapshot hs (Nat.le_add_left _ _)] at ht
    exact ht
  · rintro ⟨f,hf,ht⟩ m
    obtain ⟨s,hs⟩ := (hf.eventually (m+u m)).exists
    exact ⟨s,hs,by rw [hf.snapshot hs (Nat.le_add_left _ _)]; exact ht m⟩

end Effective

end Attainable
end
