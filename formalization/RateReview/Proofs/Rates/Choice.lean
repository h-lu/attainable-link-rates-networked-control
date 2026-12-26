module

public import RateReview.Proofs.Rates.Cut

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

namespace Description
variable (D : Description d β fast)

variable {D} (F : D.Cuts) (G : Grant K) (t : ℕ)

def bid (j k a : ℕ) := bump (F.sample (j,k,a.unpair.1)) (t+k)
def price (j k a : ℕ) := bump (bid F t j k a) (t+k)

def select (j k a : ℕ) :=
  k ≤ a.unpair.1 ∧ D.test (j,k,a.unpair.2.unpair.1) ∧
    G.accept (bid F t j k a,a.unpair.2.unpair.2)

theorem c_bid : Computable fun z : Index => bid F t z.1 z.2.1 z.2.2 :=
  pr_bump.to_comp.comp ((F.comp.comp (by fun_prop)).pair (by fun_prop))

theorem c_price : Computable fun z : Index => price F t z.1 z.2.1 z.2.2 := by
  have hp := (pr_bump (d := d)).to_comp.comp ((c_bid F t).pair
    (by fun_prop : Computable fun z : Index => t+z.2.1))
  exact hp.of_eq (fun _ => rfl)

theorem c_select : ComputablePred fun z : Index => select F G t z.1 z.2.1 z.2.2 :=
  conjunction (by fun_prop) (conjunction (Effective.preimage D.ct (by fun_prop))
    (Effective.preimage G.pr.computablePred ((c_bid F t).pair (by fun_prop))))

theorem eligible {a : ℕ → ℕ} (ha : ∀ k, select F G t j k (a k)) : D.valid j :=
  fun k => ⟨_,(ha k).2.1⟩

theorem choose (hv : D.valid j) (hx : D.target j ∈ K) :
    ∃ a, Computable a ∧ ∀ k, select F G t j k (a k) := by
  apply c_search (P := select F G t j)
    (Effective.preimage (c_select F G t) (.pair (.const _) .id))
  intro k
  obtain ⟨b,hb⟩ := hv k
  choose r hr using fun i => F.reaches j k i (tolerance_pos (t+k))
  obtain ⟨s,hs⟩ := (finite_range r).bddAbove
  let l := k+s
  have hp : StrictlyBelow (D.target j) (point (bump (F.sample (j,k,l)) (t+k))) := by
    intro i; rw [point_bump]
    exact hr _ _ ((hs (mem_range_self i)).trans (Nat.le_add_left ..))
  obtain ⟨m,hm⟩ := G.complete hx hp
  exact ⟨Nat.pair l (Nat.pair b m),by
    simpa only [select,bid,Nat.unpair_pair] using
      And.intro (show k ≤ l by unfold l; omega) (And.intro hb hm)⟩

theorem price_eq (j k a i) : point (price F t j k a) i =
    point (F.sample (j,k,a.unpair.1)) i + tolerance (t+k) * 2 := by
  rw [price,bid,point_bump,point_bump]; ring

theorem licensed (hu : IsUpperSet K) {a} (ha : select F G t j k a) :
    Ledger.Inside K (point (price F t j k a)) (tolerance (t+k)) := by
  have hx := G.inside hu ha.2.2
  exact ⟨_,interior_subset hx,fun i => by rw [price,point_bump]⟩

theorem price_bound (j k a i) :
    0 ≤ point (price F t j k a) i ∧
      point (price F t j k a) i ≤ (β:ℝ) + tolerance t * 2 := by
  rw [price_eq]
  constructor <;> linarith [F.bound (j,k,a.unpair.1) i,tolerance_pos (t+k),
    Slow.tol_down (Nat.le_add_right t k)]

theorem late (hf : fast = true) {a} (ha : select F G t j k a) (hs : s ≤ k) (i) :
    point (D.value (j,0,s)) i ≤ point (price F t j k a) i := by
  obtain ⟨r,_,hr⟩ := (F.spec (j,k,a.unpair.1) i).2
  have hx : point (D.value (j,0,s)) i ≤ point (F.sample (j,k,a.unpair.1)) i := by
    simpa [D.same hf] using hr s (Nat.lt_succ_of_le (hs.trans ha.1))
  rw [price_eq]
  linarith [tolerance_pos (t+k)]

end Description

end Rates

end Attainable
end
