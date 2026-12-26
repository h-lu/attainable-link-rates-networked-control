module

public import RateReview.Proofs.Offerings.Install

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Realize
open Effective Grid Rhythm Offer Offerings Ledger Wire Branch

variable {d : ℕ} {h β : ℚ} {x : Vec d} {p : Plant} {j : Pricing d} {s : Protocol p}
    {i : Fin d} {k n a t : ℕ} {w : Bool} {D : RangeData d} {q : Request d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J C}
    {R : Menu d} {f : Tape d} {B : Amount}

theorem windows {r : Budget p} (hl : Legal p s) (hm : Meets s r)
    (hx : OfKind X s r) : ∃ N, WindowBound s r N ∧ (X = .D → Computable N) := by
  by_cases hX : X = .D
  · subst X
    obtain ⟨_,N,hN,he⟩ := hx
    exact ⟨N,he,fun _ => hN⟩
  obtain ⟨N,hN⟩ := modulus_of_meets hl hm
  exact ⟨_,hN,fun h => (hX h).elim⟩

theorem algorithm {r : Budget p} (hx : OfKind X s r) (h : X = .C ∨ X = .D) :
    Algorithmic s := by
  rcases h with rfl|rfl
  · exact hx
  exact (show Algorithmic s ∧ _ from hx).1

theorem from_windows (hj : Distinguished p j)
    (ha : Attains p τ X s (fill p j x))
    (hc : ∀ i t, charge f i t ≤ cost s (selected hj i) t) :
    Achieves X f x := by
  obtain ⟨N,hN,he⟩ := windows ha.1.legal ha.2.1 ha.2.2
  refine ⟨fun k => N (k+1),?_,fun h => (he h).comp Primrec.succ.to_comp⟩
  intro k i a n
  have hx : 0 ≤ x i := by rw [← fill_selected hj x i]; exact ha.2.1.1 _
  by_cases hn : N (k+1) ≤ n
  · obtain ⟨hn',hw⟩ := hN (k+1) (Nat.succ_pos k)
    have h := hw (selected hj i) a n hn
    rw [average,fill_selected hj,div_le_iff₀ (Nat.cast_pos.mpr (hn'.trans hn) : (0:ℝ) < n),
      mul_comm _ (n:ℝ)] at h
    have hb : blockCost (charge f i) a n ≤ blockCost (cost s (selected hj i)) a n :=
      Finset.sum_le_sum fun _ _ => hc i _
    exact (hb.trans h).trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Slow.tol_down (Nat.le_succ k))) (Nat.cast_nonneg n)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  exact (charge_le f i a n).trans ((Nat.cast_le.mpr (le_of_not_ge hn)).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hx (tolerance_pos _).le))))

def limit (B : Amount) (k : ℕ) := B (k+1)*2^(k+1)+1

theorem c_limit (h : Computable B) : Computable (limit B) := by
  have hp : Primrec fun k => (2:ℕ)^(k+1 : ℕ) := by clear * -; fun_prop
  exact Primrec.succ.to_comp.comp (PR.nmul.to_comp.comp
    ((h.comp Primrec.succ.to_comp).pair hp.to_comp))

theorem to_windows (hj : Distinguished p j) (hp : CommonPeak p 2) (hl : Legal p s)
    (hc : ∀ i t, cost s (selected hj i) t = charge f i t) (hb : Cap f x B) :
    WindowBound s (fill p j x) (limit B) := by
  intro k _
  refine ⟨Nat.succ_pos _,fun e a n hn => ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
  by_cases he : ∃ i, j i = e.val
  · obtain ⟨i,hi⟩ := he
    have he' : e = selected hj i := Fin.ext hi.symm
    rw [he',fill_selected hj,average,funext (hc i),
      div_le_iff₀ (Nat.cast_pos.mpr hn' : (0:ℝ) < n)]
    have h := hb (k+1) i a n
    have hp := pay (Nat.le_of_succ_le hn : B (k+1)*2^(k+1) ≤ n)
    rw [Slow.tol_half] at h hp
    linarith
  rw [fill,dite_eq_right he]
  exact (average_le (hl.binary_le hp e) _ hn').trans (le_add_of_nonneg_right (tolerance_pos _).le)

theorem priced (hj : Distinguished p j) (hp : CommonPeak p 2)
    (hs : Safe p τ s) (hx : 0 ≤ x)
    (hc : ∀ i t, cost s (selected hj i) t = charge f i t)
    (he : X = .C ∨ X = .D → Algorithmic s) (hf : X = .S → FiniteState s)
    (ha : Achieves X f x) : x ∈ pricedRegion p j τ X := by
  obtain ⟨B,hB,hc'⟩ := ha
  have hw := to_windows hj hp hs.legal hc hB
  have hr : 0 ≤ fill p j x := by
    intro e; unfold fill; split
    · exact hx _
    exact zero_le_one
  refine ⟨s,hs,meets_of_modulus hs.legal hr hw,?_⟩
  cases X with
  | A => trivial
  | C => exact he (.inl rfl)
  | D => exact ⟨he (.inr rfl),_,c_limit (hc' rfl),hw⟩
  | S => exact hf rfl

end Realize

end Attainable
end
