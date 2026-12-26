module

public import RateReview.Proofs.Token.Fragment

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

variable {z : ℕ → ℕ → ℕ} {s : ℕ}

open Rhythm

variable (S : Ternary.Samples T X n)

theorem from_stage (hl : S.budget k + fee n (S.budget k)*2^(k+1) ≤ s) (i l) :
    blockCost (charge (bill (write n S.data)) i) (startAt n s) l ≤
      l*(1/2+tolerance k)+fee n (S.budget k) := by
  induction l using Nat.strong_induction_on generalizing s with
  | ind l ih =>
    by_cases hh : startAt n s+l ≤ startAt n (s+1)
    · have hh' := fragment _ i (S.size k s (by omega)) le_rfl hh
      exact hh'.trans (by gcongr; exact Slow.tol_down (by omega))
    let r := width n s+1
    have hr : startAt n (s+1) = startAt n s+r := by rw [start_next,Nat.add_assoc]
    have hs : s+1 ≤ r := (enough n s).trans (Nat.le_succ _)
    have hb : fee n (S.budget k)*2^(k+1) ≤ r := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ l by omega)
    have hl' := ih j (by omega) (s := s+1) (by omega)
    have hh' := fragment _ i (S.size k s (by omega)) le_rfl hr.ge
    rw [blockCost_add,← hr,Nat.cast_add]
    have he := pay hb
    rw [Slow.tol_half] at hh' he
    linarith

theorem across (ha : startAt n (S.budget k + fee n (S.budget k)*2^(k+1)) ≤ a) (i l) :
    blockCost (charge (bill (write n S.data)) i) a l ≤
      l*(1/2+tolerance k)+(2*fee n (S.budget k):ℕ) := by
  have ht := stage_lower n a
  have ht' := stage_upper n a
  have hl := (increasing n).lt_iff_lt.mp (ha.trans_lt ht')
  by_cases hh : a+l ≤ startAt n (stage n a+1)
  · have hh' := fragment _ i (S.size k (stage n a) (by omega)) ht hh
    exact hh'.trans (by gcongr; exact Slow.tol_down (by omega); omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht'.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ l by omega)
  have hr' := fragment _ i (S.size k (stage n a) (by omega)) ht hr.ge
  have hs := from_stage S (k := k) (s := stage n a+1) (by omega) i j
  rw [blockCost_add,← hr,Nat.cast_add]
  have hh' := mul_le_mul_of_nonneg_left (Slow.tol_down (Nat.le_succ k)) (Nat.cast_nonneg (α := ℝ) r)
  push_cast at *; linarith

def bound (n k q : ℕ) := 2*fee n q + startAt n (q+fee n q*2^(k+1))

theorem affordable : Achieves X (bill (write n S.data)) half := by
  refine ⟨fun k => bound n k (S.budget k),?_,fun hx => ?_⟩
  · intro k i a l
    apply paste_one (f := bill (write n S.data)) (i := i) (k := k) nonneg (m := startAt n (S.budget k+fee n (S.budget k)*2^(k+1)))
      (C := 2*fee n (S.budget k))
    intro a l ha
    exact across S (k := k) ha i l
  have h : Primrec (fun z : ℕ × ℕ => bound n z.1 z.2) := by unfold bound fee; fun_prop
  have he := h.to_comp.comp (Computable.id.pair (S.modulus hx))
  exact he.of_eq fun _ => rfl

end Token

end Attainable
end
