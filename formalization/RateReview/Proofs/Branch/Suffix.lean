module

public import RateReview.Proofs.Branch.Hub

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard


variable {A S : Type} {E : Screen S} {u : ℕ → Option A} {D : Law S A E}
  {v : ℕ → A} {k : ℕ}

structure Suffix (u : ℕ → Option A) (k : ℕ) (v : ℕ → A) : Prop where
  reset : u k = none
  tail : ∀ t, u (k+1+t) = some (v t)

theorem suffix_of (h : u 0 = none) (he : ∃ N, ∀ i ≥ N, u i ≠ none) :
    ∃ k v, Suffix u k v := by
  obtain ⟨N,hN⟩ := he
  let k := Nat.findGreatest (fun i => u i = none) N
  have hh (t) : ∃ a, u (k+1+t) = some a := by
    apply Option.ne_none_iff_exists'.mp
    by_cases h : k+1+t ≤ N
    · exact Nat.findGreatest_is_greatest (show k < _ by omega) h
    exact hN _ (by omega)
  choose v hv using hh
  exact ⟨k,v,Nat.findGreatest_spec (P := fun i => u i = none) (Nat.zero_le N) h,hv⟩

namespace Suffix
variable (h : Suffix u k v)
include h

theorem plays (hu : Obeys D u) : D.Plays v := by
  intro i
  apply hu.2 k (i+1) v _ i (Nat.lt_succ_self i)
  exact ⟨h.reset,fun t _ => by rw [show k+(t+1) = k+1+t by omega,h.tail]⟩

theorem regular [Fintype A] (hu : Regular u) : Regular v := by
  have hr := (hu.comp (g := fun t => k+1+t) (by fun_prop)).map (fun x => x.getD (v 0))
  simpa [h.tail] using hr

theorem periodic (hu : PeriodicTail u) : PeriodicTail v := by
  obtain ⟨m,d,hd,he⟩ := hu
  refine ⟨m,d,hd,fun i hi => Option.some.inj ?_⟩
  rw [← h.tail,← h.tail,← Nat.add_assoc,he _ (by omega)]

variable {I H : Type} [Fintype I] {C : Program (Option A) H I} {n : ℕ} {d : ℝ}

theorem pass (hc : C.Clears (launch v)) (hp : C.Pass n u d) : C.Pass n (launch v) d := by
  intro f t
  let g (i : ℕ) := f (i-k)
  have he (i) : g (k+i) = f i := by simp [g]
  have hh (i) : C.high n u g (k+i+1) = C.high n (launch v) f (i+1) := by
    induction i with
    | zero =>
      rw [Program.high,Program.high,show g k = f 0 from he 0,h.reset,launch]
      have hx : (C none (f 0)).Clears := hc _
      unfold Step.high
      rw [hx n (C.high n u g k),Program.high]
    | succ i ih =>
      rw [Program.high,Program.high,← Nat.add_assoc,ih,Nat.add_assoc,he,
        show k+(i+1) = k+1+i by omega,h.tail,launch]
  rw [← hh t]
  exact hp _ _
end Suffix

end Branch

end Attainable
end
