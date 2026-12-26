module

public import RateReview.Proofs.Ternary.Excursion

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

variable {T : ℕ × List ℕ → Prop} {w : List Bool} {z : List ℕ}

def plus (w : List Bool) (a n : ℕ) :=
  (initial (fun i => if w.getD (a+i) false then 1 else (0:ℕ)) n).sum

def jump (w : List Bool) (r l b n : ℕ) :=
  l+n ≤ 2*plus w b n+r ∨ l+2*plus w b n ≤ n+r

def evidence (w : List Bool) (z : List ℕ) (i : ℕ) :=
  ∀ l < w.length+1, ¬ (2*l ≤ z.getD i 0 ∧ 3^(i+1)*(2*l+1) ≤ w.length) ∨
    ∃ b < w.length, b+3^(i+1)*l ≤ w.length ∧ jump w (reserve (table z) i) l b (3^(i+1)*l)

def below (z : List ℕ) (i n : ℕ) := ∀ j < i, z.getD j 0 < n

def certifies (T : ℕ × List ℕ → Prop) (n : ℕ) (w : List Bool) (z : List ℕ) :=
  ∀ i < w.length, ¬below z i w.length ∨ (T (n,initial (table z) i) ∧ evidence w z i)

/-- Values reaching the word length need no further tests on their descendants.
The counts require a sufficiently biased subinterval for every large claim. -/
def passes (T : ℕ × List ℕ → Prop) (n : ℕ) (w : List Bool) :=
  ∃ z ∈ words (List.range (w.length+1)) w.length, certifies T n w z

@[fun_prop] theorem pr_plus :
    Primrec (fun v : List Bool × ℕ × ℕ => plus v.1 v.2.1 v.2.2) := by
  unfold plus; fun_prop

@[fun_prop] theorem pr_jump :
    PrimrecPred (fun v : List Bool × ℕ × ℕ × ℕ × ℕ =>
      jump v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  unfold jump; fun_prop

@[fun_prop] theorem pr_reserve :
    Primrec (fun v : List ℕ × ℕ => reserve (table v.1) v.2) := by
  unfold reserve; fun_prop

@[fun_prop] theorem pr_evidence :
    PrimrecPred (fun v : List Bool × List ℕ × ℕ => evidence v.1 v.2.1 v.2.2) := by
  unfold evidence reserve; fun_prop

theorem pr_passes (ht : PrimrecPred T) :
    PrimrecPred (fun v : ℕ × List Bool => passes T v.1 v.2) := by
  unfold passes certifies below; fun_prop

theorem total_plus (h : b+n ≤ N) :
    total f b n = 2*(plus (initial f N) b n : ℝ) - n := by
  induction n with
  | zero => simp [plus,initial]
  | succ n ih =>
    rw [add _ _ n 1,one,ih (by omega)]
    simp only [plus,initial_succ,List.sum_append,List.sum_singleton,
      getD_initial (show b+n<N by omega)]
    cases he : f (b+n) <;> simp [sign] <;> ring

theorem jump_iff (h : b+n ≤ N) :
    jump (initial f N) r l b n ↔ (l:ℝ) ≤ |total f b n| + r := by
  rw [total_plus h,← sub_le_iff_le_add,le_abs]
  unfold jump
  generalize plus _ _ _ = k
  have h₁ : l+n ≤ 2*k+r ↔ (l:ℝ)+n ≤ 2*k+r := by norm_cast
  have h₂ : l+2*k ≤ n+r ↔ (l:ℝ)+2*k ≤ n+r := by norm_cast
  rw [h₁,h₂]
  constructor
  · rintro (ha|ha)
    · exact .inl (by linarith)
    exact .inr (by linarith)
  rintro (ha|ha)
  · exact .inl (by linarith)
  exact .inr (by linarith)

theorem shift (f : Bits) (a b n) :
    total (fun i => f (a+i)) b n = total f (a+b) n := by
  simp [total,blockCost,Nat.add_assoc]

theorem factor (ht : ∀ i < N, T (n,initial x i)) (a) :
    passes T n (initial (fun j => word x (a+j)) N) := by
  let z := initial (fun i => min (x i) N) N
  have he (i) (hi : i < N) : z.getD i 0 = min (x i) N := getD_initial hi _
  refine ⟨z,?_,?_⟩
  · rw [length_initial]
    exact mem_words_initial fun i _ => List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..))
  intro i hi
  rw [length_initial] at hi ⊢
  apply or_iff_not_imp_left.mpr
  intro hn
  have hh := not_not.mp hn
  have hs (j) (hj : j < i) : table z j = x j := by
    have hv := hh _ hj
    rw [he j (hj.trans hi)] at hv
    rw [table,he _ (hj.trans hi)]; omega
  refine ⟨by rw [initial_congr hs]; exact ht i hi,?_⟩
  unfold evidence
  rw [length_initial,he _ hi,reserve_congr hs]
  intro l _
  apply or_iff_not_imp_left.mpr
  intro hu
  obtain ⟨hl,hN⟩ := not_not.mp hu
  obtain ⟨b,hb,hb',ho⟩ := observed x i a (hl.trans (min_le_left ..)) hN
  exact ⟨b,hb,hb',(jump_iff hb').mpr (by rw [shift]; exact ho)⟩

end Ternary

end Attainable
end
