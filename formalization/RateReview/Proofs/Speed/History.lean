module

public import RateReview.Proofs.Speed.Check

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

def run (l : List Letter) (t : ℕ) : Option D.State :=
  (fun x : Option D.State => x.bind (TM2.step D.T.m))^[t] (some (D.first l))

theorem run_zero (l) : D.run l 0 = some (D.first l) := rfl
theorem run_succ (l t) : D.run l (t+1) = (D.run l t).bind (TM2.step D.T.m) := by
  rw [run,Function.iterate_succ_apply']; rfl

def At (l : List Letter) (p : D.Face) (u : D.S) :=
  ∃ t y, D.run l t = some y ∧ D.face y = p ∧ y.stk = u

def Finished (l : List Letter) (u : D.S) := D.At l D.stop u

def Below (l : List Letter) (m : ℕ) (u : D.S) :=
  D.Finished (l++List.replicate m none) u

theorem none_after {l i} (h : D.run l i = none) (t) (ht : i ≤ t) : D.run l t = none := by
  induction t,ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [run_succ,ih]; rfl

theorem after_end {l i x} (h : D.run l i = some x) (he : D.face x = D.stop)
    (t) (ht : i < t) : D.run l t = none := by
  apply D.none_after (i := i+1) _ _ ht
  rw [run_succ,h]
  rcases x with ⟨a,b,c⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rfl

theorem agrees {l t r u} (h : D.Finished l u) (hh : D.run l t = some (D.last r)) :
    u D.T.k₁ = r.map D.output.symm := by
  obtain ⟨i,y,hi,hy,rfl⟩ := h
  rcases lt_trichotomy i t with he|rfl|he
  · rw [D.after_end hi hy _ he] at hh; contradiction
  · rw [hh] at hi
    obtain rfl := Option.some.inj hi
    exact D.last_stk r
  rw [D.after_end hh rfl _ he] at hi; contradiction

theorem progress {l p u v a} (h : D.At l p u)
    (hp : p = D.src a) (ha : D.active a u v) :
    D.At l (D.face (D.after a)) (concat (D.after a).stk v) := by
  obtain ⟨t,y,ht,rfl,rfl⟩ := h
  refine ⟨t+1,extra (D.after a) v,?_,rfl,rfl⟩
  rw [run_succ,ht]
  exact D.execute hp ha

theorem space {l t y} (h : D.run l t = some y) (k) :
    (y.stk k).length ≤ l.length + t * D.bound := by
  induction t generalizing y with
  | zero =>
    have he := Option.some.inj ((D.run_zero l).symm.trans h)
    rw [← he,first_stk]
    by_cases hh : k = D.T.k₀
    · subst k; simp [insert]
    simp [insert,hh]
  | succ t ih =>
    rw [run_succ] at h
    cases h₁ : D.run l t with
    | none => rw [h₁] at h; contradiction
    | some x =>
      specialize ih h₁
      rcases x with ⟨_|i,s,S⟩
      · rw [h₁] at h; contradiction
      rw [h₁] at h
      have hh : stepAux (D.T.m i) s S = y := Option.some.inj h
      rw [← hh,Nat.succ_mul,← Nat.add_assoc]
      exact (growth ..).trans (Nat.add_le_add ih (D.le_bound _))

end Device

end Speed

end Attainable
end
