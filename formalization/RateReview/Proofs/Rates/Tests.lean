module

public import RateReview.Proofs.Rates.Description

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Rates
open Effective QE Grid Rhythm License

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j r s k n m u : ℕ} {U : Set (Vec d)} {fast : Bool}

variable {Z : Type} [Primcodable Z]

attribute [fun_prop] Slow.c_forall

@[fun_prop] theorem c_exists {f : Z → ℕ} {P : Z → ℕ → Prop} (hf : Computable f)
    (hp : ComputablePred fun z : Z × ℕ => P z.1 z.2) :
    ComputablePred fun z => ∃ i < f z, P z i :=
  (Slow.c_forall (P := fun z i => ¬P z i) hf hp.not).not.of_eq fun _ => by simp

@[fun_prop] theorem c_all {P : Z → Fin d → Prop} (hp : ∀ i, ComputablePred fun z => P z i) :
    ComputablePred fun z => ∀ i, P z i := by
  induction d with
  | zero => exact (PR.propConst True).computablePred.of_eq fun _ => by simp
  | succ d ih =>
    exact (conjunction (hp 0) (ih (P := fun z i => P z i.succ) (fun i => hp _))).of_eq
      fun _ => (Fin.forall_fin_succ ..).symm

@[fun_prop] theorem c_rat_le {f g : Z → Fraction} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun z => (rat (f z) : ℝ) ≤ rat (g z) :=
  Effective.preimage Necessity.pr_rat_le.computablePred (hf.pair hg)

@[fun_prop] theorem c_point_le {f g : Z → RatVec d} (i : Fin d)
    (hf : Computable f) (hg : Computable g) :
    ComputablePred fun z => point (f z) i ≤ point (g z) i :=
  c_rat_le ((Necessity.pr_get i).to_comp.comp hf) ((Necessity.pr_get i).to_comp.comp hg)

theorem c_choose {X : Type} [Primcodable X] (x : X) {R : Z → X → Prop}
    (hr : ComputablePred (fun z : Z × X => R z.1 z.2)) (h : ∀ z, ∃ x, R z x) :
    ∃ f, Computable f ∧ ∀ z, R z (f z) := by
  have hh : ∀ z, ∃ i, R z (decode x i) := by
    intro z
    obtain ⟨a,ha⟩ := h z
    exact ⟨Encodable.encode a,by simpa⟩
  obtain ⟨g,hg,he⟩ := c_search (P := fun z i => R z (decode x i))
    (Effective.preimage hr (.pair .fst ((pr_decode x).to_comp.comp .snd))) hh
  exact ⟨_,(pr_decode x).to_comp.comp hg,he⟩

def bump (p : RatVec d) (k : ℕ) : RatVec d :=
  fun i => addF (Necessity.get i p) (epsF k)
def high (p q : RatVec d) : RatVec d := fun i =>
  if (rat (Necessity.get i p) : ℝ) ≤ rat (Necessity.get i q) then
    Necessity.get i q else Necessity.get i p

@[fun_prop] theorem pr_bump : Primrec (fun z : RatVec d × ℕ => bump z.1 z.2) := by
  apply Necessity.pr_vec; intro i; unfold bump; fun_prop

@[fun_prop] theorem pr_high : Primrec (fun z : RatVec d × RatVec d => high z.1 z.2) := by
  apply Necessity.pr_vec; intro i
  have hh := Necessity.pr_get (σ := Fraction) i
  exact Primrec.ite (Necessity.pr_rat_le.comp ((hh.comp .fst).pair (hh.comp .snd)))
    (hh.comp .snd) (hh.comp .fst)

@[simp] theorem point_bump (p : RatVec d) (k i) :
    point (bump p k) i = point p i + tolerance k := by
  simp [point,bump,Necessity.get]

@[simp] theorem point_high (p q : RatVec d) (i) :
    point (high p q) i = max (point p i) (point q i) := by
  unfold point high Necessity.get
  split
  · next h => exact (max_eq_right h).symm
  next h => exact (max_eq_left (le_of_not_ge h)).symm

end Rates

end Attainable
end
