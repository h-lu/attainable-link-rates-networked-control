module

public import RateReview.Proofs.Speed.Affine

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Speed
open Effective Score

open Turing TM2

namespace Device
variable (D : Device)

theorem phase (p) : Guarded D.feature (fun x => x.p = p) :=
  (Guarded.equal (D.val_phase p) D.one).replace fun x => by
    by_cases h : x.p = p <;> simp [h]

theorem match_stacks (a : D.Tile) :
    Guarded D.feature (fun x => x.main = concat (D.pre a) x.temp) := by
  refine (Guarded.every (p := fun i x => x.main i = D.pre a i ++ x.temp i) ?_).replace
    (fun _ => funext_iff.symm)
  intro i
  exact (Guarded.equal (D.val_main i) (D.val_serial (D.val_temp i) (D.pre a i))).replace
    fun _ => by simp [injective.eq_iff]

theorem covers (a : D.Tile) :
    Guarded D.feature (fun x => Covers (D.pre a) x.temp D.bound) := by
  apply Guarded.every (V := D.feature) (p := fun i x => D.bound ≤ (D.pre a i).length ∨ x.temp i = [])
  intro i
  by_cases hi : D.bound ≤ (D.pre a i).length
  · simpa only [hi,true_or] using Guarded.all D.feature
  apply (Guarded.equal (D.val_temp i) (form_zero _)).replace
  intro x
  simp only [hi,false_or,Int.natCast_eq_zero]
  exact injective.eq_iff (b := [])

theorem legal (a) : Guarded D.feature (D.allow a) := by
  cases a with
  | start =>
    exact (D.phase .prepare).and ((Guarded.equal D.val_tape D.val_n).replace fun _ => by simp)
  | apply w => exact (D.phase _).and ((D.match_stacks w).and (D.covers w))
  | _ => change Guarded _ (fun x => D.allow _ x); simp only [allow]; exact D.phase _

theorem endTest : Guarded D.feature D.done := by
  refine (D.phase .tally).and (((Guarded.equal D.val_a D.val_b).replace
    (Q := fun x => x.a = x.b) (fun x => by simp)).and ?_)
  exact (Guarded.equal (D.val_main D.T.k₁) D.val_tape).replace fun _ => by
    simp [code,injective.eq_iff]

def reader : Reader D.Frame D.Action D.Index where
  start := D.initial
  load := D.load
  push := D.tick
  allow := D.allow
  done := D.done
  feature := D.feature
  initial _ := rfl
  unit := D.one
  builds := D.val_load
  acts := D.val_tick
  legal := D.legal
  endTest := D.endTest

end Device

end Speed

end Attainable
end
