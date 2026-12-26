module

public import RateReview.Proofs.Ledger.Boundary

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Ledger
open Effective Grid Relay Scroll Rhythm Gauge Speed Offer

variable {d : ℕ} {i : Fin d} {k m t n a N : ℕ}
    {β h : ℚ} {K : Set (Vec d)} {x y z : Vec d} {ε δ : ℝ}

variable {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
  {τ : Attainable.Row}

variable {R : Menu d} {b : Events d} {p : Page}

variable {D : R.Solver} {u : ℕ → Option (Plan.Cmd D)} {v : ℕ → Plan.Cmd D}
    {B : Amount} {X : Kind}

def flag (e : Event (Action d)) : ℕ :=
  if ∃ z, e = .mark (press (Flip z)) then 1 else 0
def count (b : Events d) (n : ℕ) := (initial (flag ∘ b) n).sum

theorem counted (b : Events d) (t) : count b (t+1) = count b t + flag (b t) := by
  simp [count,initial_succ]

theorem flag_on (z) : flag (d := d) (.mark (press (Flip z))) = 1 :=
  ite_eq_left ⟨z,rfl⟩

theorem no_change (h : n ≤ m) (hh : ∀ t, n ≤ t → t < m → flag (b t) ≠ 1) :
    count b m = count b n := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hn := hh m hm (by omega)
    rw [counted,ih (by exact fun t hl hu => hh t hl (by omega))]
    have hz : flag (b m) = 0 := by
      unfold flag at hn ⊢
      split <;> simp_all
    rw [hz,Nat.add_zero]

theorem find {t} (W : Play R b) (h : flag (b t) = 1) :
    ∃ k, W.E k ∧ t+1 = W.first k := by
  unfold flag at h
  split at h
  · next hx =>
    obtain ⟨z,hz⟩ := hx
    obtain ⟨k,hk,he,_⟩ := W.marker hz
    exact ⟨k,hk,he⟩
  contradiction

theorem indexed (W : Play R b) (hk : W.E k) :
    count b (W.first k) = k+1 := by
  have he (i) (hi : W.E i) :
      count b (W.first i) = count b (W.first i-1)+1 := by
    have hh := counted b (W.first i-1)
    rwa [Nat.sub_add_cancel (W.first_pos _),W.installed hi, flag_on] at hh
  induction k with
  | zero =>
    rw [he _ hk,no_change (Nat.zero_le _)]; rfl
    intro t _ ht hf
    obtain ⟨i,hi,hh⟩ := find W hf
    have := W.increasing.monotone (Nat.zero_le i); omega
  | succ k ih =>
    rw [he _ hk]
    apply congrArg Nat.succ
    refine Eq.trans ?_ (ih (W.tale.previous hk (Nat.le_succ _)))
    apply no_change (by have := W.increasing (show k < k+1 by omega); omega)
    intro t hl hu hf
    obtain ⟨i,hi,hh⟩ := find W hf
    have hki := W.increasing.lt_iff_lt.mp (show W.first k < W.first i by omega)
    have := W.increasing.monotone (show k+1 ≤ i from hki)
    omega

def EndAt (b : Events d) (k N : ℕ) := 0 < N ∧ flag (b (N-1)) = 1 ∧ count b N = k+1

theorem end_at (W : Play R b) (hk : W.E k) : EndAt b k (W.first k) :=
  ⟨W.first_pos _,by rw [W.installed hk,flag_on],indexed W hk⟩

theorem recover_end (W : Play R b) (h : EndAt b k N) : W.E k ∧ N = W.first k := by
  obtain ⟨j,hj,he⟩ := find W h.2.1
  rw [Nat.sub_add_cancel h.1] at he
  have hx := h.2.2
  rw [he,indexed W hj] at hx
  obtain rfl := Nat.succ.inj hx
  exact ⟨hj,he⟩

theorem EndAt.congr {e : Events d} (h : EndAt b k N)
    (he : ∀ t < N, b t = e t) : EndAt e k N := by
  obtain ⟨hn,hb,hc⟩ := h
  refine ⟨hn,by rw [← he _ (by omega)]; exact hb,?_⟩
  rw [count,← initial_congr (f := flag ∘ b) (g := flag ∘ e)
    (fun i hi => congrArg flag (he i hi))]
  exact hc

end Ledger

end Attainable
end
