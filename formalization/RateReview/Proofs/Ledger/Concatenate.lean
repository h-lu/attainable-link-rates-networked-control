module

public import RateReview.Proofs.Ledger.Segments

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

def blankCmd (D : R.Solver) : Plan.Cmd D := ((D.engine.command (.input,0) none,none),false)
def read (D : R.Solver) (u : ℕ → Option (Plan.Cmd D)) (k i : ℕ) :=
  (u (k+(i+1))).getD (blankCmd D)

theorem section_of (h : u k = none) (hs : ∀ i < n, u (k+(i+1)) ≠ none) :
    Branch.Segment u k n (read D u k) := by
  refine ⟨h,fun i hi => ?_⟩
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (hs i hi)
  rw [read,ha]; rfl

theorem part (h : u 0 = none) (hn : 0 < n) :
    ∃ k N v, n = k+(1+N) ∧ Branch.Segment u k N v := by
  let k := Nat.findGreatest (fun i => u i = none) (n-1)
  have hx : k ≤ n-1 := Nat.findGreatest_le _
  have he : u k = none := Nat.findGreatest_spec (P := fun i => u i = none) (Nat.zero_le _) h
  refine ⟨k,n-1-k,_,by omega,section_of he ?_⟩
  intro i hi
  exact Nat.findGreatest_is_greatest (P := fun i => u i = none)
    (show k < k+(i+1) by omega) (show k+(i+1) ≤ n-1 by omega)

namespace Validated

variable (hu : Validated M P D τ u) (hs : Space β K) (hr : Rules M P R τ β K)
include hu hs hr

theorem all (hc : ∀ k n v, Branch.Segment u k n v → ((1+n : ℕ):ℝ)*ε ≤ 1-(β:ℝ)) (n) :
    Credit K n (bill (transmit D u) 0 n) (n*ε) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact ⟨_,hs.contains,fun i => by simp [bill]⟩
    obtain ⟨k,N,v,rfl,h⟩ := part hu.obeys.1 hn
    have hb := hu.block hs hr h
    apply join hs.convex (ih k (by omega)) (by rw [zero_add]; exact hb)
    rw [Nat.cast_add,add_mul]
    exact add_le_add le_rfl (hc _ _ _ h)

theorem contained (hw : Cap (transmit D u) x B) : x ∈ K :=
  enters hs hw (by simpa using hu.all hs hr (ε := 0) (by
    intro k n v hv; rw [mul_zero]; linarith [hs.room]))

theorem repeated (hw : Cap (transmit D u) x B) (hx : x ∉ interior K) :
    ∃ v, Repeats u v := by
  apply Offer.extract
  by_contra! hn
  obtain ⟨N,hN⟩ := hn
  let r := (1-(β:ℝ))/(1+N)
  have hp : 0 < r := div_pos (sub_pos.mpr hs.room) (by positivity)
  have he (k n v) (h : Branch.Segment u k n v) : ((1+n:ℕ):ℝ)*r ≤ 1-(β:ℝ) := by
    have hl : n < N := by
      by_contra! hh
      exact hN k v ⟨h.1,fun _ hi => h.2 _ (hi.trans_le hh)⟩
    calc
      _ ≤ (1+(N:ℝ))*r := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 1+n ≤ 1+N by omega)) hp.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨m,hm⟩ := tolerance_small hp
  have hh := short hs hw hx (hu.all hs hr he (B m*2^m+1)) hm
  omega

end Validated

end Ledger

end Attainable
end
