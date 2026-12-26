module

public import RateReview.Proofs.Ledger.Sample

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

open Nat.Partrec

def attempt (i b : ℕ) := answer (Denumerable.ofNat Code i)
  (b.unpair.1,Nat.pair i b.unpair.2)

def test (l : List ℕ) (m : ℕ) :=
  ∀ i < l.length, (l.getD i 0 = 0 ∧ ∃ b < m, l.length < attempt i b) ∨
    (0 < l.getD i 0 ∧ ∀ b < l.length, attempt i b < l.getD i 0)

@[fun_prop] theorem pr_attempt : Primrec (fun z : ℕ × ℕ => attempt z.1 z.2) := by
  unfold attempt; fun_prop

@[fun_prop] theorem pr_test : PrimrecPred (fun z : List ℕ × ℕ => test z.1 z.2) := by
  unfold test; fun_prop

theorem diagonal_exists : ∃ y : ℕ → ℕ, ∀ n, ∃ m, test (initial y n) m := by
  have hh (i) : ∃ y, (y = 0 ∧ ∀ n, ∃ b, n < attempt i b) ∨
      (0 < y ∧ ∀ b, attempt i b < y) := by
    by_cases he : ∀ n, ∃ b, n < attempt i b
    · exact ⟨0,.inl ⟨rfl,he⟩⟩
    push Not at he
    obtain ⟨n,hn⟩ := he
    exact ⟨n+1,.inr ⟨by omega,fun _ => Nat.lt_succ_of_le (hn _)⟩⟩
  choose y hy using hh
  refine ⟨y,fun n => ?_⟩
  have hi (i) : ∃ b, (y i = 0 ∧ n < attempt i b) ∨ (0 < y i ∧ ∀ b, attempt i b < y i) := by
    rcases hy i with ⟨h,h'⟩|h
    · obtain ⟨b,hb⟩ := h' n
      exact ⟨b,.inl ⟨h,hb⟩⟩
    exact ⟨0,.inr h⟩
  choose b hb using hi
  obtain ⟨m,hm⟩ := ((Finset.range n).finite_toSet.image b).bddAbove
  refine ⟨m+1,?_⟩
  rw [test,length_initial]
  intro i hi
  rw [getD_initial hi]
  rcases hb i with ⟨h,h'⟩|⟨h,h'⟩
  · exact .inl ⟨h,_,Nat.lt_succ_of_le (hm (mem_image_of_mem b (Finset.mem_range.mpr hi))),h'⟩
  exact .inr ⟨h,fun j _ => h' _⟩

theorem diagonal {a y : ℕ → ℕ} (ht : ∀ n, ∃ m, test (initial y (n+1)) m)
    (hy : ∀ k, y k ≤ a k) : ¬Dominated a := by
  rintro ⟨g,hg,hb,he⟩
  obtain ⟨c,hc⟩ := (computes_iff _).mp (hg.comp Primrec.unpair.to_comp)
  let i := Encodable.encode c
  have ha (b : ℕ) : attempt i b ≤ g (i,b.unpair.2) := by
    simp only [i,attempt,answer,Denumerable.ofNat_encode]
    cases hh : Code.evaln _ _ _ with
    | none => exact Nat.zero_le _
    | some v =>
      have hx := Part.mem_unique (Code.evaln_sound (x := v) hh) (hc (Nat.pair i b.unpair.2))
      simpa using hx.le
  have hu (n) (hn : i < n+1) :
      (y i = 0 ∧ ∃ b, n+1 < attempt i b) ∨
      (0 < y i ∧ ∀ b < n+1, attempt i b < y i) := by
    obtain ⟨m,hm⟩ := ht n
    rw [test,length_initial] at hm
    have hh := hm _ hn
    rw [getD_initial hn] at hh
    exact hh.imp_left fun h => ⟨h.1,h.2.imp fun _ ht => ht.2⟩
  obtain ⟨k,hk⟩ := hb i
  obtain ⟨s,hs⟩ := he i
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp (hc (Nat.pair i s))
  let b := Nat.pair t s
  rcases hu (i+k+b) (by omega) with ⟨_,j,hj⟩|⟨_,hh⟩
  · have := (ha j).trans (hk _)
    omega
  have hx := (hh b (by omega)).trans_le (hy i)
  simp only [Nat.unpair_pair] at ht
  have he' : attempt i b = g (i,s) := by
    change Code.evaln t c (Nat.pair i s) = some (g (i,s)) at ht
    simp [attempt,answer,b,Nat.unpair_pair,i] at ht ⊢
    rw [ht]; rfl
  rw [he'] at hx
  exact hx.not_ge hs

end Ledger

end Attainable
end
