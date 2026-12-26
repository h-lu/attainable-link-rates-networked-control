module

public import RateReview.Proofs.Range.Lists

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Necessity
open Effective Automata QE


def dyad (m k : ℕ) := mulF (natF m) (epsF k)

@[fun_prop] theorem pr_dyad : Primrec (fun z : ℕ × ℕ => dyad z.1 z.2) := by
  unfold dyad; fun_prop

@[simp] theorem rat_dyad (m k : ℕ) : (rat (dyad m k) : ℝ) = m * tolerance k := by
  simp [dyad]

theorem exists_dyad {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
    ∃ m k, x < (rat (dyad m k) : ℝ) ∧ (rat (dyad m k) : ℝ) ≤ y := by
  obtain ⟨k,hk⟩ := (tolerance_zero.eventually (gt_mem_nhds (sub_pos.mpr hy))).exists
  have hp := tolerance_pos k
  let m := ⌊x / tolerance k⌋₊
  refine ⟨m+1,k,?_⟩
  rw [rat_dyad,Nat.cast_add_one,← div_lt_iff₀ hp]
  refine ⟨Nat.lt_floor_add_one _,?_⟩
  rw [add_mul,one_mul]
  exact (add_le_add_left ((le_div_iff₀ hp).mp (Nat.floor_le
    (div_nonneg hx hp.le))) (tolerance k)).trans (by linarith)

abbrev SampleInput (α W : Type) := α × W × ℕ × Fraction
abbrev SampleData (W : Type) := W × ℕ × ℕ × ℕ

variable {α W : Type} [Primcodable α] [Denumerable W]

def trySample (B : Fraction) (T : SampleInput α W → Prop) (z : α × SampleData W) :=
  let q := dyad z.2.2.2.1 z.2.2.2.2
  if under (oneLog q) (oneLog B) ∧ T (z.1,z.2.1,z.2.2.1,q) then q else (0,0)

def sample (B : Fraction) (T : SampleInput α W → Prop) (z : α × ℕ) :=
  trySample B T (z.1,Denumerable.ofNat (SampleData W) (z.2-1))

theorem pr_sample (B : Fraction) {T : SampleInput α W → Prop} (hT : PrimrecPred T) :
    Primrec (sample B T) := by
  unfold sample trySample
  fun_prop

variable {B : Fraction} {T : SampleInput α W → Prop}

omit [Primcodable α] in
theorem sample_mem (hB : (0 : ℝ) ≤ rat B) (T : SampleInput α W → Prop) (z : α × ℕ) :
    (∃ (m : ℤ) (k : ℕ), (rat (sample B T z) : ℝ) = m * tolerance k) ∧
    0 ≤ (rat (sample B T z) : ℝ) ∧ (rat (sample B T z) : ℝ) ≤ rat B := by
  let v := Denumerable.ofNat (SampleData W) (z.2-1)
  change (∃ (m : ℤ) (k : ℕ), (rat (trySample B T (z.1,v)) : ℝ) = m * tolerance k) ∧
    0 ≤ (rat (trySample B T (z.1,v)) : ℝ) ∧ (rat (trySample B T (z.1,v)) : ℝ) ≤ rat B
  dsimp only [trySample]
  split
  · next h =>
    exact ⟨⟨v.2.2.1,v.2.2.2,by simp⟩,
      by rw [rat_dyad]; exact mul_nonneg (Nat.cast_nonneg _) (tolerance_pos _).le,
      by simpa only [under,oneLog_val] using h.1⟩
  · exact ⟨⟨0,0,by simp [rat]⟩,by simp [rat],by simpa [rat] using hB⟩

omit [Primcodable α] in
theorem sample_iff {a : α} {x : ℝ} (hx : 0 ≤ x) (hxB : x < (rat B : ℝ))
    {P : W → Prop} {F : W → ℝ}
    (hT : ∀ w q, (∃ t, T (a,w,t,q)) ↔ P w ∧ rat q ≤ F w) :
    (⨆ s : ℕ, (rat (sample B T (a,s+1)) : ℝ)) ≤ x ↔ ∀ w, P w → F w ≤ x := by
  constructor
  · intro hs w hw
    by_contra! h
    obtain ⟨m,k,hm,hk⟩ := exists_dyad hx (lt_min hxB h)
    obtain ⟨hb,hf⟩ := le_min_iff.mp hk
    obtain ⟨t,ht⟩ := (hT w _).mpr ⟨hw,hf⟩
    have hu : BddAbove (range (fun s : ℕ => (rat (sample B T (a,s+1)) : ℝ))) :=
      ⟨rat B,forall_mem_range.mpr fun s => (sample_mem (hx.trans hxB.le) T _).2.2⟩
    have h' := (le_ciSup hu (Encodable.encode (w,t,m,k))).trans hs
    apply hm.not_ge
    simpa [sample,trySample,under,oneLog_val,ht,show m * tolerance k ≤ (rat B : ℝ) by
      simpa only [rat_dyad] using hb] using h'
  · intro h
    apply ciSup_le
    intro s
    dsimp only [sample,trySample]
    split
    · next ht =>
      obtain ⟨hw,hf⟩ := (hT _ _).mp ⟨_,ht.2⟩
      exact hf.trans (h _ hw)
    · simpa [rat] using hx

end Necessity

end Attainable
end
