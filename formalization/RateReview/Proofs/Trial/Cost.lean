module

public import RateReview.Proofs.Trial.Play

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Trial
open Effective Grid Relay Reel Script Contest Dial

variable {P : ℕ} {R : Prices P} {D : Solver R} {j n t m k : ℕ} {u : ℕ → Cmd D}
  {f : ℕ → Move} {p : ℕ → ℕ}


def flag (D : Solver R) (c : Cmd D) (b : Bool) :=
  if event D c = .load then !b else ((output c.1).map (fun z => digit z b)).getD false

def costs (D : Solver R) (u : ℕ → Cmd D) (b : Bool) (i : ℕ) :=
  toll P (flag D (u i) b)

theorem loading (h : ∀ i, event D (u i) = .load) :
    costs D u false = fun _ => top P := by
  funext i
  simp [costs,flag,h,toll,Dial.peak]

def switchTime (R : Prices P) (j : ℕ) (p : ℕ → ℕ) :=
  p (cycle (R.loop j)).length + 1

namespace Run
variable (h : Run D u j f p)
include h

theorem load_iff : event D (u t) = .load ↔ t < 2*j := by
  refine ⟨fun he => ?_,h.time.load t⟩
  change (event D ∘ u) t = _ at he
  rcases lt_trichotomy t (2*j) with ht|rfl|ht
  · exact ht
  · rw [h.time.start] at he; contradiction
  obtain ⟨i,hi,hj⟩ := h.time.index t ht
  rcases hj.eq_or_lt with rfl|hj
  · rw [h.time.atTime] at he; contradiction
  rw [h.time.wait _ _ hi hj] at he; contradiction

theorem out (t) :
    output (u t).1 = if t < switchTime R j p then none
      else front (cycle (R.loop j)) (t - switchTime R j p) :=
  (project_eq (Guide.extract h.plays).1 t).trans (showing h.time t)

theorem stream (b i) : costs D u b (switchTime R j p+i) = R.batch j b i := by
  have hn : ¬ switchTime R j p + i < 2*j := by
    unfold switchTime
    have := (h.time.first (cycle (R.loop j)).length).trans (h.time.le _)
    omega
  rw [costs,flag,ite_eq_right (mt h.load_iff.mp hn),h.out,ite_eq_right (by omega),
    Nat.add_sub_cancel_left,R.scheduled]
  rfl

theorem bounded (b) : Limit (costs D u b) (R.budget j b) (gap P) := by
  refine R.limit ?_ ?_ (h.stream b)
  · intro i hi
    unfold costs
    cases flag D (u i) b
    · exact (sub_pos.mp (show 0 < top P - bottom P from separation R.high)).le
    · exact le_rfl
  intro i hi hh
  rw [costs,flag, h.out,ite_eq_left hi]
  split
  · next he =>
    have hb : b = true := hh.resolve_left (not_le_of_gt (h.load_iff.mp he))
    rw [hb]; exact le_rfl
  exact le_rfl

theorem pin {B} (hc : ∀ b, Limit (costs D u b) (R.budget n b) B) : j = n :=
  R.pin fun b => R.constraint (hc b) (h.stream b)
end Run

end Trial

end Attainable
end
