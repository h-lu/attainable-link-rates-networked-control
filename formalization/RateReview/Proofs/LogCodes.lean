module

public import RateReview.Proofs.Pricing
import Mathlib.Tactic.Ring

/-! Exact rational combinations of B and logarithms from the prescribed alphabet. -/
@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Burst

def EntryOK (P : ℕ) (v : BaseEntry) : Prop := ∀ t ∈ v.2, t.2 + 1 ≤ P

def value (B : ℝ) (v : BaseEntry) : ℝ := (rat v.1 : ℝ) * B + logValue v.2

def Coded (P : ℕ) (B x : ℝ) : Prop := ∃ v, EntryOK P v ∧ value B v = x

variable {B x y : ℝ} {P : ℕ}

@[simp] theorem log_append (a b : LogCode) :
    logValue (a ++ b) = logValue a + logValue b := by
  simp [logValue]

@[simp] theorem log_nil : logValue [] = 0 := by simp [logValue]

theorem Coded.zero (P : ℕ) (B : ℝ) : Coded P B 0 := by
  exact ⟨((0,0),[]),by simp [EntryOK],by simp [value,rat]⟩

theorem Coded.excess (P : ℕ) (B : ℝ) : Coded P B B := by
  exact ⟨((1,0),[]),by simp [EntryOK],by simp [value,rat]⟩

theorem Coded.letter {k : ℕ} (hk : 0 < k) (hP : k ≤ P) (B : ℝ) :
    Coded P B (Real.logb 2 (k : ℝ)) := by
  refine ⟨((0,0),[((1,0),k-1)]),by simp [EntryOK]; omega,?_⟩
  have he : ((k-1 : ℕ) : ℝ) + 1 = k := by rw [← Nat.cast_add_one,Nat.sub_add_cancel hk]
  simp [value,rat,logValue,he]

theorem Coded.add (hx : Coded P B x) (hy : Coded P B y) : Coded P B (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  obtain ⟨c,hc⟩ := rat_fraction (rat a.1 + rat b.1)
  refine ⟨(c,a.2 ++ b.2),?_,?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (ha t) (hb t)
  · simp only [value,hc,Rat.cast_add,log_append]
    ring

theorem scale_log (l : LogCode) (q : ℚ) :
    ∃ l' : LogCode, (∀ t ∈ l', ∃ u ∈ l, u.2 = t.2) ∧ logValue l' = q * logValue l := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons t l ih =>
    obtain ⟨l',hl,he⟩ := ih
    obtain ⟨a,ha⟩ := rat_fraction (q * rat t.1)
    refine ⟨(a,t.2) :: l',?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hw
      · exact ⟨t,List.mem_cons_self,rfl⟩
      obtain ⟨u,hu,hv⟩ := hl v hw
      exact ⟨u,List.mem_cons_of_mem t hu,hv⟩
    · simp only [logValue,List.map_cons,List.sum_cons,ha,Rat.cast_mul] at he ⊢
      rw [he]
      ring

theorem Coded.scale (hx : Coded P B x) (q : ℚ) : Coded P B ((q : ℝ)*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨l,hl,he⟩ := scale_log a.2 q
  obtain ⟨b,hb⟩ := rat_fraction (q * rat a.1)
  refine ⟨(b,l),?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,h⟩ := hl t ht
    rw [← h]; exact ha u hu
  · simp only [value,hb,Rat.cast_mul,he]
    ring

theorem Coded.sub (hx : Coded P B x) (hy : Coded P B y) : Coded P B (x-y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem Coded.nsmul (hx : Coded P B x) (n : ℕ) : Coded P B ((n : ℝ)*x) := by
  simpa using hx.scale n

theorem Coded.div (hx : Coded P B x) (n : ℕ) : Coded P B (x / n) := by
  simpa [div_eq_inv_mul] using hx.scale (n : ℚ)⁻¹

theorem Coded.block {w : ℕ → ℝ} (hw : ∀ i, Coded P B (w i)) (a n : ℕ) :
    Coded P B (blockCost w a n) := by
  induction n with
  | zero => simpa using Coded.zero P B
  | succ n ih => rw [blockCost_add,blockCost_one]; exact ih.add (hw _)

def alphabetCosts (P : ℕ) : Set ℝ := Real.logb 2 '' ((fun k : ℕ => (k : ℝ)) '' Icc 1 P)

theorem alphabetCosts_finite (P : ℕ) : (alphabetCosts P).Finite :=
  ((finite_Icc 1 P).image _).image _

theorem alphabetCosts_coded (B : ℝ) (hx : x ∈ alphabetCosts P) : Coded P B x := by
  obtain ⟨_,⟨k,hk,rfl⟩,rfl⟩ := hx
  exact Coded.letter hk.1 hk.2 B

theorem cost_mem {p : Plant} {s : Protocol p} (hp : CommonPeak p P)
    (hl : Legal p s) (e : Edge p) (i : ℕ) : cost s e i ∈ alphabetCosts P :=
  ⟨_,⟨s.clock e i,⟨(hl.1 e i).1,(hl.1 e i).2.trans_eq (hp.2 e)⟩,rfl⟩,rfl⟩

end Burst

end Attainable
end
