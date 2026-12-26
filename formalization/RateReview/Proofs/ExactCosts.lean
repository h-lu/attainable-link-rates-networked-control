module

public import RateReview.Proofs.ZeroBasis

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Effective
open QE


def oneLog (a : Fraction) : LogCode := [(a,1)]
def natF (n : ℕ) : Fraction := (n,0)
def epsF (n : ℕ) : Fraction := (1,2^n-1)
def expense (l : List ℕ) : LogCode := l.map fun k => ((1,0),k-1)
def under (c d : LogCode) : Prop := logValue c ≤ logValue d
def scaleLog (a : Fraction) (c : LogCode) := c.map fun t => (mulF a t.1,t.2)

abbrev Window := ℕ × ℕ × ℕ
def word (z : Plant × List ℕ) (w : Window) : List ℕ :=
  initial (fun i => timeAt z.1 (z.2,w.1,w.2.1+i)) w.2.2
def costCode (z : Plant × List ℕ) (w : Window) : LogCode := expense (word z w)

@[fun_prop] theorem pr_oneLog : Primrec oneLog := by
  unfold oneLog
  fun_prop

@[fun_prop] theorem pr_natF : Primrec natF := by
  unfold natF
  fun_prop

@[fun_prop] theorem pr_epsF : Primrec epsF := by
  unfold epsF
  fun_prop

@[fun_prop] theorem pr_expense : Primrec expense := by
  unfold expense
  fun_prop

@[fun_prop] theorem pr_scaleLog : Primrec (fun t : Fraction × LogCode => scaleLog t.1 t.2) := by
  unfold scaleLog
  fun_prop

@[fun_prop] theorem pr_word : Primrec (fun t : (Plant × List ℕ) × Window => word t.1 t.2) := by
  unfold word
  fun_prop

@[fun_prop] theorem pr_costCode : Primrec (fun t : (Plant × List ℕ) × Window => costCode t.1 t.2) := by
  unfold costCode
  fun_prop

@[fun_prop] theorem pr_under : PrimrecPred (fun z : LogCode × LogCode => under z.1 z.2) :=
  pr_log_le

@[simp] theorem oneLog_val (a : Fraction) : logValue (oneLog a) = rat a := by
  simp [oneLog,logValue,show (1:ℝ)+1 = 2 by norm_num]

@[simp] theorem natF_val (a : ℕ) : (rat (natF a) : ℝ) = a := by simp [natF,rat]

@[simp] theorem epsF_val (n : ℕ) : (rat (epsF n) : ℝ) = tolerance n := by
  rw [rat_den,show den (epsF n) = 2^n from Nat.sub_add_cancel (by exact Nat.two_pow_pos n)]
  simp [epsF,tolerance]

@[simp] theorem scaleLog_val (a : Fraction) (c : LogCode) :
    logValue (scaleLog a c) = rat a * logValue c := by
  induction c with
  | nil => simp [scaleLog]
  | cons t c ih =>
    simp only [scaleLog,List.map_cons,logValue,List.sum_cons,rat_mulF,Rat.cast_mul] at *
    rw [ih]; ring

theorem expense_succ (a : List ℕ) {k : ℕ} (hk : 1 ≤ k) :
    logValue (expense (a ++ [k])) = logValue (expense a) + Real.logb 2 k := by
  have he : ((k-1 : ℕ) : ℝ) + 1 = k := by rw [← Nat.cast_add_one,Nat.sub_add_cancel hk]
  simp only [expense,List.map_append,Burst.log_append]
  congr 1
  simp [logValue,rat,he]

theorem sum_initial (f : ℕ → ℕ) {n : ℕ} (hf : ∀ i < n, 1 ≤ f i) :
    logValue (expense (initial f n)) = ∑ i ∈ Finset.range n, Real.logb 2 (f i) := by
  induction n with
  | zero => simp [initial,expense]
  | succ n ih =>
    rw [initial_succ,expense_succ _ (hf n (Nat.lt_succ_self _)),
      ih (fun i hi => hf i (by omega)),Finset.sum_range_succ]

theorem costCode_eq {p : Plant} (hp : Valid p) (l : List ℕ) (e : Edge p) (a n : ℕ) :
    logValue (costCode (p,l) (e.val,a,n)) =
      blockCost (cost (coded p (table l)) e) a n := by
  unfold costCode word
  exact sum_initial _ (fun i _ => ((coded_legal hp (table l)).1 e _).1)

theorem Agree.costCode {p : Plant} (hp : Valid p) {l : List ℕ} {f : Stream} {k : ℕ}
    (h : Agree p k (table l) f) (e : Edge p) {a n : ℕ} (han : a+n ≤ k) :
    logValue (Effective.costCode (p,l) (e.val,a,n)) = blockCost (cost (coded p f) e) a n := by
  rw [costCode_eq hp]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [cost,cost,h.clock (show a+i < k by omega)]

end Effective

end Attainable
end
