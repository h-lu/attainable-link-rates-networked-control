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

namespace Walk

variable {W : Walk D} {i j k N n : ℕ} {m : Memory A}

theorem before (hr : W.Ready j m i) (hi : i < N) (hw : ∀ t < N, W.legal t) :
    (∀ t, i ≤ t → t < N → W.event t = .wait) ∨
    ∃ a, M.good a m ∧ ∃ k, W.After j m i a k := by
  cases m with
  | inr b => exact .inr ⟨b,process hr rfl (.inr rfl)⟩
  | inl n =>
    obtain ⟨s,hs,h₀,h₁⟩ := hr
    obtain ⟨a,ha⟩ : ∃ a, W.ask i = some a := by
      have hl := hw _ hi
      rw [legal,hs] at hl
      cases he : W.ask i with
      | some a => exact ⟨a,rfl⟩
      | none => rw [he] at hl; exact False.elim hl
    by_cases hg : M.good a (.inl n)
    · exact .inr ⟨a,process ⟨s,hs,h₀,h₁⟩ ha (.inr hg)⟩
    obtain ⟨k,t,_,hid,ht,_,ht₂⟩ := check hs ha
    have hz : t 2 = 0 := by
      rw [ht₂,h₀]; exact not_not.mp hg
    have he := W.step (q' := dead) (t := t) ht (by simp [Solver.instruction,execute,val,hz])
    have hb : N ≤ k+1 := by
      by_contra! h
      have hl := hw _ h
      rw [legal,he.2] at hl
      exact hl
    left
    intro r hri hrN
    rcases lt_or_ge r k with h|h
    · exact (hid.2 r hri h).2
    rw [show r = k by omega,W.label ht]; rfl

def Part (W : Walk D) (N j : ℕ) (m : Memory A) (i : ℕ) (a : A) (k : ℕ) :=
  M.good a m ∧ i ≤ k ∧ (k < N → W.event k = .mark a) ∧
  (∀ t, i ≤ t → t < k → t < N → W.event t = .wait) ∧
  (k+1 < N → W.Ready (j+1) (M.act a m) (k+1))

theorem part_exists (hw : ∀ t < N, W.legal t) (ht : ∀ m, ∃ a, M.good a m)
    (hr : i < N → W.Ready j m i) : ∃ a k, W.Part N j m i a k := by
  by_cases hb : ∀ t, i ≤ t → t < N → W.event t = .wait
  · obtain ⟨a,ha⟩ := ht m
    exact ⟨a,max i N,ha,le_max_left ..,by omega,fun t h _ h' => hb t h h',by omega⟩
  have hi : i < N := by by_contra! h; exact hb (by intros; omega)
  obtain ⟨a,k,ha,hk⟩ : ∃ a k, M.good a m ∧ W.After j m i a k := by
    obtain ⟨a,ha,k,hk⟩ := (before (hr hi) hi hw).resolve_left hb
    exact ⟨a,k,ha,hk⟩
  exact ⟨a,k,ha,hk.1.1,fun _ => hk.2.2.1,fun t h h' _ => (hk.1.2 t h h').2,
    fun _ => hk.2.2.2.1⟩

theorem pad (hw : ∀ t < N, W.legal t) (ht : ∀ m, ∃ a, M.good a m)
    (hl : ∀ t < n, t < N → W.event t = .load) (hs : n < N → W.event n = .start)
    (hr : n+1 < N → W.Ready 0 (.inl n) (n+1)) :
    ∃ e f p, (∀ t < N, e t = W.event t) ∧ Timing e n f p ∧ M.accepts n f := by
  let X (j : ℕ) := {z : Memory A × ℕ // z.2 < N → W.Ready j z.1 z.2}
  have H (j) (x : X j) := part_exists hw ht x.property
  choose a k hc using H
  let r : (j : ℕ) → X j := Nat.rec
    (motive := X) ⟨(.inl n,n+1),hr⟩
    fun j x => ⟨(M.act (a j x) x.val.1,k j x+1),(hc j x).2.2.2.2⟩
  let f j := a j (r j)
  let p j := k j (r j)
  have he (j) : M.state n f j = (r j).val.1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Mission.state,ih]
  have hi (j) : beginAt n p j = (r j).val.2 := by cases j <;> rfl
  have hr' (j) : W.Part N j (M.state n f j) (beginAt n p j) (f j) (p j) := by
    rw [he,hi]; exact hc j (r j)
  have hle (j) := (hr' j).2.1
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun i => hle (i+1)
  have hgt (j) : n < beginAt n p j := by
    cases j with
    | zero => exact Nat.lt_succ_self _
    | succ j =>
      exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hle 0) (hp.monotone (Nat.zero_le j)))
  let e (t : ℕ) : Event A := if t < N then W.event t else if t < n then .load else
      if t = n then .start else if h : ∃ i, p i = t then .mark (f h.choose) else .wait
  refine ⟨e,f,p,fun t h => ite_eq_left h,⟨?_,?_,hle,?_,?_⟩,fun j => (hr' j).1⟩
  · intro t h
    by_cases h' : t < N
    · exact (ite_eq_left h').trans (hl _ h h')
    simp [e,h',h]
  · by_cases h : n < N
    · exact (ite_eq_left h).trans (hs h)
    simp [e,h]
  · intro i
    by_cases h : p i < N
    · exact (ite_eq_left h).trans ((hr' i).2.2.1 h)
    have ht' := (hgt i).trans_le (hle i)
    have hex : ∃ j, p j = p i := ⟨i,rfl⟩
    simp only [e,h,ite_false,ht'.not_gt,ht'.ne',dite_eq_left hex,hp.injective hex.choose_spec]
  · intro i t ht' ht''
    by_cases h : t < N
    · exact (ite_eq_left h).trans ((hr' i).2.2.2.1 t ht' ht'' h)
    have hh := (hgt i).trans_le ht'
    have hn : ¬∃ j, p j = t := by
      rintro ⟨j,rfl⟩
      have hj : j < i := hp.lt_iff_lt.mp ht''
      cases i with
      | zero => omega
      | succ i => exact (Nat.not_lt.mpr (hp.monotone (Nat.le_of_lt_succ hj))) ht'
    simp [e,h,hh.not_gt,hh.ne',hn]

end Walk

end Relay

end Attainable
end
