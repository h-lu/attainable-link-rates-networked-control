module

public import RateReview.Proofs.Relay.Timing

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Relay
open Effective Score Grid Counter


open Mission Phase
variable {A : Type} [Fintype A] {M : Mission A} {D : M.Solver}


namespace Mission.Solver

variable (D : M.Solver) (n : ℕ) (f : ℕ → A)

def request (t : ℕ) (s : D.State) : Option A :=
  if t < n then none else some (if (s.1 : Phase D) = choose then f (s.2 1) else f 0)

def drive : ℕ → D.State
  | 0 => D.engine.initial
  | i+1 => D.engine.run (drive i) (D.request n f i (drive i))

def produce : Walk D where
  ask t := D.request n f t (D.drive n f t)
  pos := D.drive n f
  init := rfl
  next _ := rfl

theorem opens : (D.produce n f).Opens n := by
  simp [Walk.Opens,produce,request]

variable {D n f}

theorem runs (D : M.Solver) (hf : M.accepts n f) : ∃ p, (D.produce n f).Runs n f p := by
  let W := D.produce n f
  let X (j : ℕ) := {i // n < i ∧ W.Ready j (M.state n f j) i}
  have step (j) (x : X j) : ∃ k, W.After j (M.state n f j) x.val (f j) k := by
    have hh := x.property.2
    have he : W.Request (M.state n f j) x.val (f j) := by
      generalize hval : x.val = i at hh ⊢
      have hvv : n < i := hval ▸ x.property.1
      cases hm : M.state n f j with
      | inl m =>
        rw [hm] at hh
        obtain ⟨s,hs,_,hs'⟩ := hh
        change D.request n f i (W.pos i) = some (f j)
        rw [hs]
        unfold request
        rw [ite_eq_right (not_lt.mpr hvv.le)]
        simp [hs']; intro h; exact (h rfl).elim
      | inr b =>
        have hv := hf j
        rw [hm] at hv
        exact hv
    exact (Walk.process hh he (.inr (hf j))).2
  choose k hk using step
  let r : (j : ℕ) → X j := Nat.rec
    (motive := X) ⟨n+1,Nat.lt_succ_self n,(Walk.loaded (D.opens n f)).2.2.2⟩
    fun j x => ⟨k j x+1, Nat.lt_succ_of_le (x.property.1.le.trans (hk j x).1.1),
      (hk j x).2.2.2.1⟩
  let p (j) := k j (r j)
  have he (j) : beginAt n p j = (r j).val := by cases j <;> rfl
  exact ⟨p,D.opens n f,hf,fun i => by rw [he]; exact hk i (r i)⟩

theorem plays (D : M.Solver) (hf : M.accepts n f) :
    D.law.Plays (D.produce n f).commands := by
  obtain ⟨_,h⟩ := D.runs hf
  exact Walk.plays _ h.good

theorem stops (D : M.Solver) (hf : M.accepts n f) (hs : M.freezes n f) :
    ∃ k, ∀ i ≥ k, (D.produce n f).commands i = (D.produce n f).commands k ∧
      (D.produce n f).pos i = (D.produce n f).pos k := by
  obtain ⟨p,hp⟩ := D.runs hf
  obtain ⟨j,a,hj⟩ := hs
  have h := hp.atStart j
  rw [hj] at h
  let k := beginAt n p j
  let W := D.produce n f
  obtain ⟨s,hs⟩ := h
  have hk : n < k := (Nat.le_add_right _ _).trans (hp.time.first _)
  have ht (i : ℕ) (hi : k ≤ i) : W.pos i = (frozen a,s) := by
    induction i,hi using Nat.le_induction with
    | base => exact hs
    | succ i hi ih => exact (Walk.holds ih).2.2
  have hr (i) (hi : k ≤ i) : W.ask i = some (f 0) := by
    change D.request n f i (W.pos i) = _
    rw [ht i hi]
    unfold request
    rw [ite_eq_right (by omega)]
    simp
  refine ⟨k,fun i hi => ⟨?_,(ht i hi).trans (ht k le_rfl).symm⟩⟩
  change W.commands i = W.commands k
  rw [Walk.commands,Walk.commands,hr i hi,hr k le_rfl,ht i hi,ht k le_rfl]

end Mission.Solver


end Relay

end Attainable
end
