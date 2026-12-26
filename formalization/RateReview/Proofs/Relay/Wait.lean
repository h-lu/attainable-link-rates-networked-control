module

public import RateReview.Proofs.Relay.Walk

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

variable (W : Walk D) {i j k : ℕ} {s t : Store} {a : A}

variable {W}

theorem wait_steps {r : ℕ} (h : W.pos i = (delay a,s)) (h₁ : s 2 + r = s 1) :
    ∃ j t, i+r ≤ j ∧ W.Idle i j ∧ W.pos j = (work a (D.code a).start,t) ∧
      Preserves 2 s t := by
  induction r generalizing i s with
  | zero =>
    have hs : s 2 = s 1 := h₁
    obtain ⟨hi,he⟩ := idle_block (q' := work a (D.code a).start) (t := s) h
      (by simp [Solver.instruction,execute,val,hs]) rfl
    exact ⟨_,_,by omega,hi,he,fun _ _ => rfl⟩
  | succ r ih =>
    have hs : s 2 ≠ s 1 := by omega
    obtain ⟨hi,he⟩ := idle_block (q' := bump a) (t := s) h
      (by simp [Solver.instruction,execute,val,hs]) rfl
    let u := assign s 2 (some 2) true
    obtain ⟨hj,hu⟩ := idle_block (q' := delay a) (t := u) he rfl rfl
    obtain ⟨j,t,ht,ht',hw,hp⟩ := ih hu (by simp [u,assign,val]; omega)
    exact ⟨j,t,by omega,hi.trans (hj.trans ht'),hw,
      fun k hk => (hp k hk).trans (Function.update_of_ne hk.ne ..)⟩

theorem check (h : W.pos i = (choose,s)) (ha : W.ask i = some a) :
    ∃ j t, i+s 1 ≤ j ∧ W.Idle i j ∧ W.pos j = (test a,t) ∧
      t 1 = s 1 ∧ t 2 = M.next a (s 0) := by
  let u := assign s 2 none false
  obtain ⟨hi,hu⟩ := idle_block (q' := delay a) (t := u) h (by rw [ha]; rfl) rfl
  obtain ⟨j,v,hj,hj',hv,hp⟩ := wait_steps hu (r := s 1) (by simp [u,assign,val])
  obtain ⟨t,ht,hp',he⟩ := D.correct a v
  obtain ⟨k,hk,hw⟩ := compute ht hv
  refine ⟨k,t,by have := hk.1; omega,hi.trans (hj'.trans hk),hw,?_,?_⟩
  · rw [hp' 1 (by decide),hp 1 (by decide)]; simp [u,assign]
  rw [he,hp 0 (by decide)]; simp [u,assign]

theorem test_pass (h : W.pos j = (test a,t)) (hh : W.Good) : t 2 ≠ 0 := by
  intro hz
  have he := W.step (q' := dead) (t := t) h (by simp [Solver.instruction,execute,val,hz])
  have ht := hh (j+1)
  rw [legal,he.2] at ht
  exact ht

theorem emits (h : W.pos j = (test a,t)) (ht : t 2 ≠ 0) :
    W.Idle j (j+2) ∧ W.legal (j+2) ∧ W.event (j+2) = .mark a ∧
      ∃ u, W.pos (j+2+1) = ((if M.final a then frozen a else choose),u) ∧
        u 0 = t 2 ∧ u 1 = t 1+1 := by
  obtain ⟨h₀,hc⟩ := idle_block (q' := count a) (t := t) h
    (by simp [Solver.instruction,execute,val,ht]) rfl
  let v := assign t 1 (some 1) true
  obtain ⟨h₁,he⟩ := idle_block (q' := emit a) (t := v) hc rfl rfl
  let u := assign v 0 (some 2) false
  have hm := W.step (q' := if M.final a then frozen a else choose) (t := u) he rfl
  refine ⟨h₀.trans h₁,hm.1,(W.label he).trans rfl,u,hm.2,?_,?_⟩ <;>
    simp [u,v,assign,val]

theorem holds (h : W.pos i = (frozen a,t)) :
    W.legal i ∧ W.event i = .mark a ∧ W.pos (i+1) = (frozen a,t) := by
  have ht := W.step (q' := frozen a) (t := t) h rfl
  exact ⟨ht.1,(W.label h).trans rfl,ht.2⟩

end Walk


end Relay

end Attainable
end
