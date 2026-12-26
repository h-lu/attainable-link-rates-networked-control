module

public import RateReview.Proofs.Ledger.Credit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

variable {f : Tape d} (S : Scene f)

def surplus (β : ℚ) (ε : ℝ) (k : ℕ) := if k = 0 then S.first 0 * (1-(β:ℝ)-ε) else 0

def Funded (β : ℚ) (K : Set (Vec d)) (N : ℕ) (ε : ℝ) :=
  ∀ k, S.E k → S.first k < N → ∀ n : ℕ, S.first k+n ≤ N →
    ∃ y ∈ K, ∀ i, n*y i+n*ε ≤ n*point (S.band k).1 i + surplus S β ε k

theorem blank (hs : Space β K) (h : S.E 0 → n ≤ S.first 0) :
    Credit K n (bill f 0 n) (n*(1-(β:ℝ))) := by
  refine ⟨_,hs.contains,fun i => ?_⟩
  have he : bill f 0 n i = n := S.blank h i
  rw [he,ceiling]
  exact le_of_eq (by ring)

theorem piece (hf : Funded S β K N ε) (hk : S.E k) (hn : S.first k+n ≤ N) (hp : 0 < n)
    (hl : S.E (k+1) → S.first k+n ≤ S.first (k+1)) :
    Credit K n (bill f (S.first k) n) (n*ε-surplus S β ε k) := by
  obtain ⟨y,hy,hh⟩ := hf k hk (by omega) n hn
  exact ⟨y,hy,fun i => by unfold bill; linarith [S.start hk hl i,hh i]⟩

theorem accumulated (hs : Space β K) (hf : Funded S β K N ε)
    (hk : S.E k) (hn : S.first k ≤ N) :
    Credit K (S.first k) (bill f 0 (S.first k)) (S.first k*ε + surplus S β ε k) := by
  induction k with
  | zero =>
    apply (blank S hs (n := S.first 0) (fun _ => le_rfl)).relax
    simp only [surplus,ite_true]
    exact le_of_eq (by ring)
  | succ k ih =>
    have hh := S.up (show k < k+1 by omega)
    have he := S.prev hk (Nat.le_succ k)
    have hx := ih he (hh.le.trans hn)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hh.le
    have hy := piece S hf he (n := m) (by omega) (by omega) (by intro; omega)
    rw [hm]
    apply join hs.convex hx (by rw [zero_add]; exact hy)
    simp only [Nat.cast_add,surplus,Nat.succ_ne_zero,ite_false]
    linarith

theorem coverage (hs : Space β K) (hf : Funded S β K N ε)
    (he : ε ≤ 1-(β:ℝ)) : Credit K N (bill f 0 N) (N*ε) := by
  by_cases hh : S.E 0 → N ≤ S.first 0
  · exact (blank S hs hh).relax (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  push Not at hh
  have hex : ∃ i, ¬ (S.E i ∧ S.first i < N) :=
    ⟨N,fun h => h.2.not_ge (S.up.id_le _)⟩
  have hn := Nat.find_spec hex
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro he; rw [he] at hn; contradiction)
  have ht := not_not.mp (Nat.find_min hex (show k < Nat.find hex by omega))
  rw [hk,Nat.succ_eq_add_one] at hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht.2.le
  have hx := accumulated S hs hf ht.1 ht.2.le
  have hy := piece S hf ht.1 (n := m) le_rfl (by omega)
    (fun hk => le_of_not_gt fun hb => hn ⟨hk,hb⟩)
  apply join hs.convex hx (by rw [zero_add]; exact hy)
  rw [Nat.cast_add]
  linarith

end Ledger

end Attainable
end
