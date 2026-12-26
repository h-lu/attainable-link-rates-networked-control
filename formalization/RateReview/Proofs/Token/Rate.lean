module

public import RateReview.Proofs.Token.Aligned

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Token
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}
    {T : ℕ × List ℕ → Prop} {X : Kind}

variable {A : Type} {p : A → Symbol} {u : ℕ → Option A} {v : ℕ → A}
    {w : Trace} {e d : Bool} {δ : ℝ}

open Rhythm
variable {B : Amount}

def half : Vec 2 := fun _ => 1/2
def three : Vec 2 := fun _ => 3/4

theorem nonneg : 0 ≤ half := fun _ => by change (0:ℝ) ≤ 1/2; norm_num
theorem three_eq : phi half = three := by funext; norm_num [half,three,phi]

def flag (b : Bool) (i : Fin 2) := if i=0 then b else !b
def showAt (v : Symbol) : Rhythm.Output 2 := v.map fun z => flag z.1
def bill (w : Trace) := showAt ∘ w

def weighted (i : Fin 2) (e : Bool) := Dial.bit (flag e i)
def direction (i : Fin 2) (s : ℝ) := if i=0 then s else -s

theorem paid (hs : w a ≠ none) (i) :
    charge (bill w) i a = weighted i (sign (w a)) := by
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hs
  simp [charge,bill,showAt,hb,sign,Rhythm.cost,weighted]

theorem price (e i) : weighted i e = (1 + direction i (Ternary.sign e))/2 := by
  cases e <;> fin_cases i <;> norm_num [weighted,Dial.bit,flag,direction,Ternary.sign]

theorem entails (hs : Solid w) (hc : Cap (bill w) half B) : Changes w := by
  intro a
  by_contra! h
  let i : Fin 2 := if sign (w a) then 0 else 1
  have hg (j) : charge (bill w) i (a+j) = 1 := by
    rw [paid (hs _) _,h]
    unfold i
    cases sign (w a) <;> norm_num [weighted,Dial.bit,flag]
  have hx : 1 ≤ half i := hc.test (m := a) fun n => by simp [blockCost,hg]
  norm_num [half] at hx

theorem constant_sum {c : ℕ → ℝ} {s : ℝ} (hc : ∀ j < n, c (a+j) = s) :
    blockCost c a n = n*s := by
  rw [blockCost,Finset.sum_congr (s₂ := Finset.range n) (g := fun _ => s) rfl
    (fun i hi => hc i (Finset.mem_range.mp hi))]
  simp

theorem Block.uniform (hb : Block w a n e) (j) (hj : j < n+2) (i) :
    charge (bill w) i (a+j) = weighted i e := by
  have h : ∃ b, w (a+j) = some (e,b) := by
    cases j with
    | zero => exact ⟨_,hb.first⟩
    | succ j =>
      rw [← Nat.add_assoc]
      rcases (show j ≤ n by omega).eq_or_lt with rfl|hh
      · exact ⟨_,hb.last⟩
      exact ⟨_,hb.body _ hh⟩
  obtain ⟨b,h⟩ := h
  simp [charge,bill,h,showAt,Rhythm.cost,weighted]

theorem repeated {i' : Fin 2} {c : ℕ → ℝ} {q : ℕ} (h : ∀ m, ∀ j < q, c (a+q*m+j) = weighted i' (f m))
    (b l) : blockCost c (a+q*b) (q*l) =
      q*((l:ℝ) + direction i' (Ternary.total f b l))/2 := by
  induction l with
  | zero => simp [direction]
  | succ l ih =>
    rw [Nat.mul_succ,blockCost_add,ih,Nat.add_assoc,← Nat.mul_add,
      constant_sum (h (b+l)),price,Ternary.add _ _ l 1,Ternary.one,Nat.cast_succ]
    unfold direction
    split <;> ring

theorem balanced (hb : ∀ i, Block w (a+(n+2)*i) n (f i)) (hc : Cap (bill w) half B) :
    Ternary.Balanced f := by
  intro ε hε
  obtain ⟨k,hk⟩ := Ledger.tolerance_small hε
  refine ⟨2*B k,fun b l => ?_⟩
  have hh (i : Fin 2) : direction i (Ternary.total f b l) ≤ l*ε + 2*B k := by
    have hs := hc k i (a+(n+2)*b) ((n+2)*l)
    rw [repeated (fun m j hj => (hb m).uniform j hj i) b l,half] at hs
    push_cast at hs
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+2 by positivity)
    have hl : (0:ℝ) ≤ ((n:ℝ)+2)*l := by positivity
    linarith [mul_le_mul_of_nonneg_left hk.le hl,Nat.cast_nonneg (α := ℝ) (B k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) (B k))]
  rw [abs_le]
  exact ⟨neg_le.mp (show -Ternary.total f b l ≤ _ from hh 1),hh 0⟩

theorem branch (hw : good T w) (hs : Solid w) (he : Exact n w) (hc : Cap (bill w) half B) :
    Ternary.Branch T n := by
  obtain ⟨_,hb,ht⟩ := series hw hs (entails hs hc) he
  exact Ternary.path (balanced hb hc) ht

end Token

end Attainable
end
