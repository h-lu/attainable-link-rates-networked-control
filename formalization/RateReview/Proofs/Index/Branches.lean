module

public import RateReview.Proofs.Index.Limit

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Index
open Effective Grid Rhythm Offer Offerings Ledger

variable {x y : ℕ → ℕ} {j k i n m a l : ℕ} {b : Bool} {L : ℕ → Prop}
    {τ : Attainable.Row} {X : Kind} {t : ℝ} {v : Vec 4}
    {I A : Type} [Fintype I] {N : Score.Machine I A (1/4)}
    {B : Amount} {f : Tape 4}

open Scroll Gauge
variable {J Z : Type} [Fintype J] {M : Speed.Meter I A} {P : Speed.Meter J Z}


def chosen (x : ℕ → ℕ) := fun i => (x i).unpair.1

@[simp] theorem path (n a x k) :
    test b (key 0 n a) (initial x (k+1)) ↔
      Contest.done (node n (initial (chosen x) k)) (x k).unpair.2 := by
  have hh : (initial x (k+1)).take k = initial x k := by
    rw [initial_succ]
    simp
  simp [test,branch,hh,map_initial]
  rfl

@[simp] theorem fast (n a x k) :
    test b (key 2 n a) (initial x (k+1)) ↔
      Contest.done (Contest.slice n (Nat.pair a k)) (x k) := by
  simp [test,row]

theorem analytic_low (h : Line.Outcome M P (menu b) τ X v (key 0 n a) x) : Analytic n := by
  obtain ⟨_,_,_,hs⟩ := open_case h (by simp) (by simp)
  exact ⟨chosen x,fun k => (Contest.halts_iff _).mpr ⟨_,(path (b := b) n a x k).mp (hs.accept k)⟩⟩

theorem third_low (h : Line.Outcome M P (menu b) τ X v (key 2 n a) x) : Contest.Third n := by
  obtain ⟨_,_,_,hs⟩ := open_case h (by simp) (by simp)
  exact ⟨a,fun k => (Contest.halts_iff _).mpr ⟨_,(fast (b := b) n a x k).mp (hs.accept k)⟩⟩

theorem fourth_low (h : Line.Outcome M P (menu b) τ X (split (real (Nat.pair 1 n))) (key 1 n a) x) :
    Fourth n := by
  obtain ⟨B,f,S,hs⟩ := open_case h (by simp) (by simp)
  refine ⟨a,fun i => ?_⟩
  by_contra! hn
  have hh (j) : halts (failure n a i j) := not_not.mp (hn j)
  obtain ⟨m,hm⟩ := tolerance_small (tolerance_pos (i+4))
  obtain ⟨k,hk,he⟩ := appears hh (B m*2^m)
  have hl := S.floor hs.rates (hs.installed k) 0 m (hk.trans (Nat.le_succ _))
  rw [hs.band,page,stage_eq (by simp) (by simp)] at hl
  change point (stage (key 1 n a) k) 0 ≤ _ at hl
  simp only [stage_value,delay,family_key,instance_key,witness_key,tag_key,ite_true,he] at hl
  linarith

theorem first_low (h : Line.Outcome M P (menu b) τ X v (key 3 n a) x) :
    halts n := by
  obtain ⟨k,hk⟩ := closed_case h (by simp)
  have ha : test b (key 3 n a) (initial x (k+1)) := hk.accept
  simp [test] at ha
  exact (Contest.halts_iff _).mpr ⟨a,ha.1⟩

theorem second_low (h : Line.Outcome (convert N) P (menu b) τ X v (key 4 n a) x) :
    Contest.Second n := by
  obtain ⟨k,hk⟩ := closed_case h (by simp)
  refine ⟨a,(halting N _).mp (fun t => ?_)⟩
  have hh := hk.paid t
  rw [page,base_eq] at hh
  exact (hh rfl).1

end Index

end Attainable
end
