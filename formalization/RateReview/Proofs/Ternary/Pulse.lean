module

public import RateReview.Proofs.Ternary.Letters

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

def sign (b : Bool) : ℝ := if b then 1 else -1

def total (f : Bits) := blockCost (sign ∘ f)

@[simp] theorem abs_sign (u) : |sign u| = 1 := by cases u <;> norm_num [sign]

@[simp] theorem empty (f a) : total f a 0 = 0 := blockCost_zero _ _
@[simp] theorem one (f a) : total f a 1 = sign (f a) := blockCost_one _ _

theorem add (f a m n) : total f a (m+n) = total f a m + total f (a+m) n :=
  blockCost_add ..

theorem via_zero (f a n) : total f a n = total f 0 (a+n) - total f 0 a := by
  rw [add f 0 a n,zero_add,add_sub_cancel_left]

theorem total_le (f : Bits) (a n) : |total f a n| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add f _ _ 1,one,Nat.cast_succ]
    exact (abs_add_le ..).trans (add_le_add ih (abs_sign _).le)

theorem solid {d : Bool} (h : ∀ i < n, f (a+i) = d) : total f a n = n * sign d := by
  simp only [total,blockCost,Function.comp_apply]
  rw [Finset.sum_congr (s₂ := Finset.range n) (g := fun _ => sign d) rfl
    (fun i hi => congrArg sign (h i (Finset.mem_range.mp hi)))]
  simp

theorem plus_mod (t l b : ℕ) (h : t%b+l < b) :
    (t+l)%b = t%b+l := by
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt h]

theorem reach (t l b : ℕ) (h : t%b+l=b) : (t+l)%b = 0 := by
  rw [← Nat.mod_add_mod,h,Nat.mod_self]

def height (m t : ℕ) := min (t%(2*(m+1))) (2*(m+1)-t%(2*(m+1)))

theorem height_le (m t) : height m t ≤ m+1 := by unfold height; omega

theorem rise (m t) : (height m (t+1) : ℝ) = height m t + sign (pulse m t) := by
  have hh := Nat.mod_lt t (by omega : 0 < 2*(m+1))
  have ht : (t+1)%(2*(m+1)) =
      if t%(2*(m+1))+1 < 2*(m+1) then t%(2*(m+1))+1 else 0 := by
    split
    · exact plus_mod _ _ _ (by assumption)
    exact reach _ _ _ (by omega)
  simp only [sign,pulse,decide_eq_true_eq]
  split
  · rw [show height m (t+1) = height m t+1 by unfold height; split at ht <;> omega]
    simp
  have he : height m t = height m (t+1)+1 := by unfold height; split at ht <;> omega
  rw [he]; push_cast; ring

theorem sum_pulse (m a n) :
    total (pulse m) a n = (height m (a+n):ℝ) - height m a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add _ _ n 1,one,ih,← Nat.add_assoc,rise]
    ring

theorem bounded (m a n) : |total (pulse m) a n| ≤ m+1 := by
  rw [sum_pulse,abs_le]
  have hu : ∀ i, (height m i : ℝ) ≤ m+1 := fun i => by exact_mod_cast height_le _ _
  constructor <;> linarith [hu a,hu (a+n),Nat.cast_nonneg (α := ℝ) (height m a),
    Nat.cast_nonneg (α := ℝ) (height m (a+n))]

theorem run (a : ℕ) (hl : 2*l ≤ m) :
    ∃ b, a ≤ b ∧ b ≤ a+l ∧ ∃ d, ∀ i < l, pulse m (b+i) = d := by
  let r := a%(2*(m+1))
  have hr : r < 2*(m+1) := Nat.mod_lt _ (by omega)
  have hp (b : ℕ) (h : b%(2*(m+1))+l ≤ m+1) (i : ℕ) (hi : i < l) :
      pulse m (b+i) = true := by
    rw [pulse,plus_mod _ _ _ (by omega)]
    exact decide_eq_true (by omega)
  have hn (b : ℕ) (h : m+1 ≤ b%(2*(m+1))) (h' : b%(2*(m+1))+l ≤ 2*(m+1))
      (i : ℕ) (hi : i < l) : pulse m (b+i) = false := by
    rw [pulse,plus_mod _ _ _ (by omega)]
    exact decide_eq_false (by omega)
  by_cases h : r+l ≤ m+1
  · exact ⟨a,le_rfl,Nat.le_add_right ..,true,hp a h⟩
  by_cases h' : r ≤ m+1
  · let b := a+(m+1-r)
    have hb : b%(2*(m+1)) = m+1 := by
      unfold b; rw [plus_mod _ _ _ (by omega)]; omega
    exact ⟨b,by omega,by omega,false,hn _ hb.ge (by omega)⟩
  by_cases h'' : r+l ≤ 2*(m+1)
  · exact ⟨a,le_rfl,Nat.le_add_right ..,false,hn a (by omega) h''⟩
  let b := a+(2*(m+1)-r)
  have hb : b%(2*(m+1)) = 0 := reach _ _ _ (by omega)
  exact ⟨b,by omega,by omega,true,hp _ (by omega)⟩

end Ternary

end Attainable
end
