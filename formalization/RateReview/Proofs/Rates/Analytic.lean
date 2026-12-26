module

public import RateReview.Proofs.Rates.Tree

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Name
open Necessity

variable {l : List ℕ} {a : ℕ → ℕ} {c : Fraction} {t : ℕ}

variable {f : Tape d} {B : Amount} (S : Scene f)
  (he : ∀ k, S.E k)
  (hb : ∀ k, S.band k = steady (cost d c t (initial a (k+1))))
include he hb

theorem lower (hw : Cap f x B) (hx : x ∈ box d h) (hc : h < rat c) :
    value d a ≤ x := by
  intro i
  by_contra! hh
  have hp : x i < min (value d a i) (rat c : ℝ) :=
    lt_min hh ((hx i).2.trans_lt (by exact_mod_cast hc))
  obtain ⟨m,hm⟩ := Ledger.tolerance_small (half_pos (sub_pos.mpr hp))
  let k := B m * 2^m
  have hl := S.floor hw (he k) i m (Nat.le_succ k)
  rw [hb] at hl
  change point (cost d c t (initial a (k+1))) i ≤ _ at hl
  rw [cost_eq] at hl
  linarith [(sub_bounds (name d a) (k+1) c i).1, tolerance_pos (t+(initial a (k+1)).length)]

theorem upper {X : Kind} (hx : BinaryName (digit d ∘ a) x) (hX : X ≠ .D) :
    Achieves X f x := by
  have hn : 0 ≤ x := by
    intro i
    rw [binary_iff.mp hx i]
    exact Real.ofDigits_nonneg _
  apply S.rates (L := fun m => m+2) (b := fun _ => 0) hn he _ (fun h => (hX h).elim)
  intro m k hk _ i
  rw [hb]
  refine ⟨?_,.inr le_rfl⟩
  change point (cost d c t (initial a (k+1))) i ≤ _
  rw [cost_eq,length_initial]
  have h := Slow.tol_down (show m+3 ≤ k+1 by omega)
  have hu := Slow.tol_down (show m+3 ≤ t+(k+1) by omega)
  rw [Slow.tol_half (m+2),Slow.tol_half (m+1)] at h hu
  linarith [(sub_bounds hx (k+1) c i).2,tolerance_pos (m+1)]

theorem recover {T : Tree d} {G : Grant K}
    (hu : RelativeUpper h U) (hr : ∀ y, y ∈ U ↔ y ∈ box d h ∧
      ∃ (b : ℕ → Rhythm.Column d) (z : ℕ → ℕ), BinaryName b y ∧
        ∀ n, T (initial b n,initial z n))
    (hw : Cap f x B) (hx : x ∈ box d h) (hc : h < rat c)
    (ha : ∀ k, pass T G c t (initial a (k+1))) : x ∈ U := by
  have hh := lower S he hb hw hx hc
  exact hu.2 _ ((hr _).mpr
    ⟨fun i => ⟨Real.ofDigits_nonneg _,(hh i).trans (hx i).2⟩,_,_,name d a,certified ha⟩)
    _ hx hh

end Name

end Rates

end Attainable
end
