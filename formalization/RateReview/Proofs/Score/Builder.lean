module

public import RateReview.Proofs.Score.Chart

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


open List.Vector

variable {s t u : Store} {k n m : ℕ} {C D : Chart}

def Preserves (k : ℕ) (s t : Store) := ∀ i, i < k → t i = s i

theorem Preserves.trans (h : Preserves k s t) (h' : Preserves k t u) :
    Preserves k s u := fun i hi => (h' i hi).trans (h i hi)

theorem Preserves.mono (h : Preserves k s t) (hk : m ≤ k) : Preserves m s t :=
  fun i hi => h i (hi.trans_le hk)

def read (s : Store) (a : Fin n → ℕ) := ofFn fun i => s (a i)

@[simp] theorem read_get (s : Store) (a : Fin n → ℕ) (i : Fin n) :
    (read s a).get i = s (a i) := get_ofFn _ _

@[simp] theorem read_head (s : Store) (a : Fin (n+1) → ℕ) :
    (read s a).head = s (a 0) := by rw [← get_zero, read_get]

theorem read_cons (s : Store) (a : Fin n → ℕ) (j : ℕ) :
    read s (Fin.cons j a) = s j ::ᵥ read s a := by
  apply List.Vector.ext
  intro i
  cases i using Fin.cases <;> simp

theorem read_tail (s : Store) (a : Fin (n+1) → ℕ) :
    (read s a).tail = read s (fun i : Fin n => a i.succ) := by
  apply List.Vector.ext
  intro i
  rw [get_tail,read_get,read_get]
  rfl

theorem Preserves.read_eq {a : Fin n → ℕ} (h : Preserves k s t) (ha : ∀ i, a i < k) :
    read t a = read s a := congrArg ofFn (funext fun i => h _ (ha i))

def Total (C : Chart) := ∀ s, ∃ t, Run C s t

theorem Total.seq (h : Total C) (h' : Total D) : Total (Score.seq C D) := by
  intro s
  obtain ⟨t,ht⟩ := h s
  obtain ⟨u,hu⟩ := h' t
  exact ⟨u,run_seq.mpr ⟨t,ht,hu⟩⟩

def put (k : ℕ) (a : Option ℕ) (d : ℕ) := single (.put k a d)

theorem run_put {a d} : Run (put k a d) s t ↔ t = Function.update s k (val s a + d) := by
  simp only [put,run_single,Op.ok,Op.step,true_and]

theorem total_put (k a d) : Total (put k a d) := fun _ => ⟨_,run_put.mpr rfl⟩

def Write (C : Chart) (k : ℕ) (F : Store → ℕ) :=
  Total C ∧ ∀ s t, Run C s t → Preserves k s t ∧ t k = F s

theorem write_put (k a d) : Write (put k a d) k (fun s => val s a + d) := by
  refine ⟨total_put _ _ _,fun s t h => ?_⟩
  rw [run_put.mp h]
  exact ⟨fun i hi => Function.update_of_ne hi.ne ..,Function.update_self ..⟩

def Builds (f : List.Vector ℕ n → ℕ) :=
  ∀ k : ℕ, ∀ a : Fin n → ℕ, (∀ i, a i < k) → ∃ C, Write C k fun s => f (read s a)

/-- Store all the subexpressions above the protected input registers. -/
theorem batch (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Builds (g i))
    {a : Fin m → ℕ} (ha : ∀ i, a i < k) :
    ∃ C, Total C ∧ ∀ s t, Run C s t →
      Preserves k s t ∧ ∀ i, t (k+i.val) = g i (read s a) := by
  induction n with
  | zero =>
    refine ⟨single .skip,fun s => ⟨s,(run_single _).mpr ⟨trivial,rfl⟩⟩,fun s t h => ?_⟩
    obtain rfl : t = s := ((run_single _).mp h).2
    exact ⟨fun _ _ => rfl,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨C,ht,hc⟩ := ih (fun i => g i.castSucc) fun _ => hg _
    obtain ⟨D,ht',hd⟩ := hg (Fin.last n) (k+n) a (fun i => by have := ha i; omega)
    refine ⟨seq C D,ht.seq ht',fun s t h => ?_⟩
    obtain ⟨u,h₁,h₂⟩ := run_seq.mp h
    obtain ⟨hu,hw⟩ := hc _ _ h₁
    obtain ⟨ht'',he⟩ := hd _ _ h₂
    refine ⟨hu.trans (ht''.mono (by omega)),fun i => ?_⟩
    cases i using Fin.lastCases with
    | last => rw [← hu.read_eq ha]; exact he
    | cast i => exact (ht'' _ (show k + i.val < k+n by omega)).trans (hw _)

theorem compose {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Builds f) (hg : ∀ i, Builds (g i)) : Builds fun a => f (ofFn fun i => g i a) := by
  intro k a ha
  obtain ⟨C,ht,hc⟩ := batch g hg ha
  obtain ⟨D,ht',hd⟩ := hf (k+n) (fun i => k+i.val) (fun i => by omega)
  refine ⟨seq (seq C D) (put k (some (k+n)) 0),(ht.seq ht').seq (total_put _ _ _),fun s t h => ?_⟩
  obtain ⟨v,hv,h'⟩ := run_seq.mp h
  obtain ⟨u,hu,hv'⟩ := run_seq.mp hv
  obtain ⟨hp,he⟩ := hc _ _ hu
  obtain ⟨hq,he'⟩ := hd _ _ hv'
  obtain ⟨hr,he''⟩ := (write_put ..).2 _ _ h'
  refine ⟨(hp.trans (hq.mono (by omega))).trans hr,?_⟩
  change t k = v (k+n) at he''
  rw [he'',he']
  exact congrArg (fun x => f (ofFn x)) (funext he)

end Score

end Attainable
end
