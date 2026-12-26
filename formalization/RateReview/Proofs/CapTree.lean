module

public import RateReview.Proofs.FiniteBranching

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


abbrev BoundData := Plant × List Fraction × Fraction × LogCode

def endTest (z : BoundData) (n : ℕ) (l : List ℕ) :=
  ∀ i ∈ List.range z.1.links.length, ∀ a < n,
    under (costCode (z.1,l) (i,a,n-a))
      (oneLog (mulF (natF (n-a)) (z.2.1.getD i (0,0))) ++ z.2.2.2)

def capTest (z : BoundData) (n : ℕ) (l : List ℕ) :=
  safeAtBound (z.1,l,n,z.2.2.1) ∧ endTest z n l

def capLevel (z : BoundData) (n : ℕ) := level z.1 (capTest z) n

@[fun_prop] theorem pr_endTest :
    PrimrecPred (fun z : BoundData × ℕ × List ℕ => endTest z.1 z.2.1 z.2.2) := by
  unfold endTest; fun_prop

@[fun_prop] theorem pr_capTest :
    PrimrecPred (fun z : BoundData × ℕ × List ℕ => capTest z.1 z.2.1 z.2.2) := by
  unfold capTest; fun_prop

@[fun_prop] theorem pr_capLevel :
    PrimrecPred (fun z : BoundData × ℕ => capLevel z.1 z.2) :=
  pr_level (p := Prod.fst) (T := capTest) Primrec.fst pr_capTest

variable {p : Plant} {b : List Fraction} {r : Fraction} {c : LogCode}
    {f : Stream} {l : List ℕ} {n : ℕ}

theorem endTest_iff (hp : Valid p) (h : Agree p n (table l) f) :
    endTest (p,b,r,c) n l ↔ ∀ (e : Edge p) a, a < n →
      blockCost (cost (coded p f) e) a (n-a) ≤
        ((n-a : ℕ) : ℝ)*prices p b e + logValue c := by
  apply forall_range
  intro e
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp only [under,h.costCode hp e (by omega : a+(n-a) ≤ n),Burst.log_append,oneLog_val,
    rat_mulF,Rat.cast_mul,natF_val,prices]

theorem endTests_iff (hp : Valid p) :
    (∀ n, endTest (p,b,r,c) n (initial f (limit p n))) ↔
    Bucket (coded p f) (prices p b) (logValue c) := by
  simp_rw [endTest_iff hp (agree_initial p _ f)]
  constructor
  · intro h e a n hn
    simpa only [Nat.add_sub_cancel_left] using h (a+n) e a (by omega)
  · exact fun h _ e a ha => h e a _ (by omega)

theorem capTests_iff (hp : Valid p) :
    (∀ n, capTest (p,b,r,c) n (initial f (limit p n))) ↔
    SafeAt p (coded p f) (rat r) ∧ Bucket (coded p f) (prices p b) (logValue c) := by
  unfold capTest
  rw [forall_and,endTests_iff hp]
  refine and_congr ?_ Iff.rfl
  simp only [safeAtBound,SafeAt,(agree_initial p _ f).safe hp,coded_legal hp,true_and]

theorem serial_bucket {s : Protocol p} (hl : Legal p s) (R : Budget p) (B : ℝ) :
    Bucket (coded p (serial s)) R B ↔ Bucket s R B := by
  simp only [Bucket,blockCost,cost,serial_time hl]

theorem capLevels_iff (hp : Valid p) :
    (∀ n, capLevel (p,b,r,c) n) ↔
    ∃ s, SafeAt p s (rat r) ∧ Bucket s (prices p b) (logValue c) := by
  unfold capLevel
  rw [levels_iff]
  constructor
  · rintro ⟨f,_,h⟩
    exact ⟨_,(capTests_iff hp).mp h⟩
  · rintro ⟨s,hs,hb⟩
    refine ⟨serial s,serial_mem s,(capTests_iff hp).mpr ⟨?_,(serial_bucket hs.1 _ _).mpr hb⟩⟩
    exact ⟨coded_legal hp _,fun n => (serial_safe hs.1 _ _).mpr (hs.2 n)⟩

theorem chooseBound {p : Plant} {s : Protocol p} {R : Budget p}
    {b : Excess} {B : ℝ} (h : Allows b B) (hb : Bucket s R B) :
    ∃ c, Allows b (logValue c) ∧ Bucket s R (logValue c) := by
  cases b with
  | fixed c =>
    have he : B = logValue c := h.2
    subst B
    exact ⟨c,h,hb⟩
  | someFinite =>
    obtain ⟨k,hk⟩ := exists_nat_gt B
    refine ⟨oneLog (natF k),⟨by simp,trivial⟩,?_⟩
    intro e a n hn
    rw [oneLog_val,natF_val]
    exact (hb e a n hn).trans (add_le_add_right hk.le _)

def allowedCode (b : Excess) (c : LogCode) : Prop := Allows b (logValue c)

@[fun_prop] theorem pr_allowedCode (b : Excess) : PrimrecPred (allowedCode b) := by
  have h : PrimrecPred (fun c => under [] c) := pr_log_le.comp (.const []) .id
  cases b with
  | someFinite => exact h.of_eq fun c => by simp [under,allowedCode,Allows]
  | fixed d =>
    have h' : PrimrecPred (fun c => under c d ∧ under d c) := by fun_prop
    exact (h.and h').of_eq fun c => by simp [under,allowedCode,Allows,le_antisymm_iff]

end Effective

end Attainable
end
