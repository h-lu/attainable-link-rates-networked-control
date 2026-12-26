module

public import RateReview.Proofs.Ternary.Upper

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ternary
open Effective Grid

variable {i j k l m n a b t h q r N : ℕ} {x y : ℕ → ℕ} {f g : Bits}

theorem down (x : ℕ → ℕ) (a n) :
    |total (word (tail x)) a n| ≤ |total (word x) (3*a) (3*n)| + (4*(x 0:ℝ)+10) := by
  rw [triples]
  obtain ⟨hp,hn⟩ := abs_le.mp (bounded (x 0) a n)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (le_refl
    |2 * total (pulse (x 0)) a n + total (word (tail x)) a n|),Nat.cast_nonneg (α := ℝ) (x 0)]

theorem current (x : ℕ → ℕ) (a) (hl : 2*l ≤ x 0) :
    ∃ b, a ≤ b ∧ b < a+3*(l+1) ∧ (l:ℝ) ≤ |total (word x) b (3*l)| := by
  obtain ⟨b,hb,hb',d,hd⟩ := run ((a+2)/3) hl
  refine ⟨3*b,by omega,by omega,?_⟩
  rw [triples,solid hd]
  have hh := abs_le.mp (total_le (word (tail x)) b l)
  cases d
  · apply le_trans _ (neg_le_abs _)
    simp only [sign,Bool.false_eq_true,ite_false]; linarith
  apply le_trans _ (le_abs_self _)
  simp only [sign,ite_true]; linarith

/-- The two equal letters outweigh all possible choices in the third slot.
Peeling off earlier levels costs a uniform amount. -/
theorem excursion (x : ℕ → ℕ) (i a) (hl : 2*l ≤ x i) :
    ∃ b, a ≤ b ∧ b < a + 3^(i+1)*(l+1) ∧
      (l:ℝ) ≤ |total (word x) b (3^(i+1)*l)| + reserve x i := by
  induction i generalizing x a with
  | zero =>
    simpa [reserve,initial] using current x a hl
  | succ i ih =>
    obtain ⟨b,hb,hb',h⟩ := ih (tail x) ((a+2)/3) hl
    rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc 3 _ l,reserve_tail]
    refine ⟨3*b,by omega,by omega,?_⟩
    push_cast
    linarith [down x b (3^(i+1)*l)]

theorem observed (x : ℕ → ℕ) (i a) (hl : 2*l ≤ x i)
    (hn : 3^(i+1)*(2*l+1) ≤ n) :
    ∃ b < n, b+3^(i+1)*l ≤ n ∧
      (l:ℝ) ≤ |total (word x) (a+b) (3^(i+1)*l)| + reserve x i := by
  obtain ⟨b,hb,hb',h⟩ := excursion x i a hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 2*l+1 = l+1+l by omega,Nat.mul_add] at hn
  exact ⟨k,by omega,by omega,h⟩

end Ternary

end Attainable
end
