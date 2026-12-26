module

public import RateReview.Proofs.Ledger.Diagonal

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace License
open Effective QE Grid Necessity Ledger Nat.Partrec

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {k n m : ℕ}

variable {X : Type} [Primcodable X]

def decode (x : X) (n : ℕ) := (Encodable.decode n).getD x
@[fun_prop] theorem pr_decode (x : X) : Primrec (decode x) := by unfold decode; fun_prop

@[simp] theorem decode_encode (x y : X) : decode x (Encodable.encode y) = y := by
  simp [decode]

def zero (d : ℕ) : RatVec d := fun _ => natF 0

structure Listing (X : Type) [Primcodable X] where
  ok : ℕ → Prop
  item : ℕ → X
  po : PrimrecPred ok
  pi : Primrec item

theorem enumerate (x : X) {P : X → Prop} (hp : REPred P) :
    ∃ L : Listing X, ∀ y, P y ↔ ∃ i, L.ok i ∧ L.item i = y := by
  have hh : REPred (fun i => P (decode x i)) := by
    unfold REPred at *
    exact hp.comp (pr_decode x).to_comp
  obtain ⟨g,hg,he⟩ := halts_index hh
  let ok (n : ℕ) := (Code.evaln n.unpair.2 (Denumerable.ofNat Code (g n.unpair.1)) 0).isSome = true
  have ho : PrimrecPred ok := by
    exact Primrec.eq.comp (Primrec.option_isSome.comp (pr_run.comp
      ((Primrec.snd.comp .unpair).pair (((Primrec.ofNat _).comp
        (hg.comp (.comp .fst .unpair))).pair (.const _))))) (.const _)
  have h (i) : P (decode x i) ↔ ∃ t, ok (Nat.pair i t) := by
    rw [← not_iff_not,← he]
    simp [NeverHalts,ok,Nat.unpair_pair,Code.eval_eq_rfindOpt,Nat.rfindOpt_dom,
      Option.isSome_iff_exists]
  refine ⟨⟨ok,fun n => decode x n.unpair.1,ho,by fun_prop⟩,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := (h (Encodable.encode y)).mp (by simpa)
    exact ⟨_,hi,by simp [Nat.unpair_pair]⟩
  rintro ⟨j,hj,rfl⟩
  exact (h _).mpr ⟨j.unpair.2,by rw [Nat.pair_unpair]; exact hj⟩

def mix (q : Fraction) (a b : RatVec d) : RatVec d :=
  fun i => addF (mulF q (get i a)) (mulF (Rhythm.other q) (get i b))

@[fun_prop] theorem pr_mix : Primrec (fun z : Fraction × RatVec d × RatVec d =>
    mix z.1 z.2.1 z.2.2) := by
  apply pr_vec; intro i; unfold mix; fun_prop

theorem point_mix (q : Fraction) (a b : RatVec d) :
    point (mix q a b) = (rat q : ℝ) • point a + (1-(rat q:ℝ)) • point b := by
  funext i
  simp only [point,mix,rat_addF,rat_mulF,Rat.cast_add,Rat.cast_mul,
    Rhythm.other_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Necessity.get]

def Weight (q : Fraction) := 0 ≤ rat q ∧ rat q ≤ 1

@[fun_prop] theorem pr_weight : PrimrecPred Weight := by
  have hp : PrimrecPred fun q : Fraction => rat (natF 0) ≤ rat q ∧ rat q ≤ rat (natF 1) :=
    (pr_fraction_le.comp (.const _) .id).and
      (pr_fraction_le.comp .id (.const _))
  exact hp.of_eq (fun q => by simp [Weight,natF,show rat (0,0) = 0 by simp [rat],
    show rat (1,0) = 1 by simp [rat]])

end License

end Attainable
end
