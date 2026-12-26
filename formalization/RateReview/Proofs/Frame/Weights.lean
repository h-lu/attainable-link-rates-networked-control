module

public import RateReview.Proofs.Frame.Inverse

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Frame
open Effective Grid Wire Library Branch

variable {S A : Type} {E : Screen S} {D : Law S A E}
  {C : Clock} {z : ℕ → Tick C A} {u : ℕ → Option A}
  {t j k i m n N : ℕ} {a b : A} {x y : Option A} {f : ℕ → A}

open Storage

variable {H I : Type} [Fintype I] {P : Program (Option A) H I} {δ : ℝ}
    {X Y : Storage.Vector I} {q q' : Tick C A} {h g : ℕ → H}


def Similar (X Y : Storage.Vector I) :=
  (∀ i, |data Y i| ≤ 1) ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ data X = fun i => data Y i * r

def Simple : Step I → Prop
  | .start _ => True
  | .update _ => True
  | .read _ b => b = Storage.zero
  | _ => False

def Compares (X Y : Storage.Vector I) :=
  Similar X Y ∧ (∀ d : ℝ, 0 ≤ d → X none ≤ 7-d → Y none ≤ 7-d) ∧
    (∀ τ, Y none ≤ 7-Offer.margin τ → X none ≤ 7-Offer.margin τ)

theorem same_off (X Y : Storage.Vector I) (n) :
    Compares (Step.high n X .off) (Step.high n Y .off) := by
  rw [Step.high_off,Step.high_off]
  exact ⟨⟨by simp,1,one_pos,le_rfl,by funext i; simp⟩,fun _ _ h => h,fun _ h => h⟩

theorem compare (h : Similar X Y) {o : Step I} (ho : Simple o) (n) :
    Compares (Step.high n X o) (Step.high n Y o) := by
  obtain ⟨hb,r,hr,hr',he⟩ := h
  cases o with
  | centered => cases ho
  | charge => cases ho
  | start V =>
    rw [Step.high_start,Step.high_start]
    exact ⟨⟨fun i => (V i).unit n,1,one_pos,le_rfl,by funext i; simp⟩,fun _ _ h => h,fun _ h => h⟩
  | update M =>
    rw [Step.high_update,Step.high_update]
    refine ⟨⟨fun i => ((M i).bound zero_le_one hb).trans (by norm_num),
      r,hr,hr',?_⟩,fun _ _ h => h,fun _ h => h⟩
    rw [data_pair,he]; exact funext fun i => Gauge.scale _ _ _
  | read w b =>
    change b = Storage.zero at ho
    subst b
    simp only [Compares,Step.high_read,Similar,data_pair,pair,Storage.zero,Rat.cast_zero,
      sub_zero,he,Gauge.scale]
    refine ⟨⟨by simp,1,one_pos,le_rfl,by funext i; simp⟩,?_,?_⟩
    · intro d hd hh
      have hn : w.act (data Y) ≤ 0 := by nlinarith
      nlinarith
    intro τ hh
    cases τ with
    | base => rw [Offer.margin] at *; nlinarith
    | reserve =>
      rw [Offer.margin] at hh
      linarith [(le_abs_self (-(w.act (data Y)))).trans (by
        rw [abs_neg]; exact w.bound zero_le_one hb : |-(w.act (data Y))| ≤ 1/4)]

theorem pause (h : Similar X Y) (n) : Similar (Step.high n X .pause) Y := by
  obtain ⟨hb,r,hr,hr',he⟩ := h
  refine ⟨hb,r/4,by positivity,by linarith,?_⟩
  rw [Step.high_pause,data_pair]
  funext i
  change data X i / 4 = _
  rw [he]; ring

end Frame

end Attainable
end
