module

public import RateReview.Proofs.Speed.Stack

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

theorem close {s : Bool} {u v : List Bool} {m : ℕ} (hu : u ≠ []) (hv : v.length < m+u.length)
    (n : ℕ) (l : List Letter) :
    let x := D.box n m l (D.last (rational s u v)) D.blank
    ∃ y t, t ≤ m + 2*(rational s u v).length + 4 ∧ D.Walk x y t ∧ D.done y := by
  let w := (D.last (rational s u v)).stk
  let x := D.box n m l (D.last (rational s u v)) D.blank
  let d (r : List Bool) : D.Frame := ⟨.bottom,n,m,r.length+1,bits r,w,D.blank⟩
  have hd (r) : D.Walk x (d r) (1+r.length) := by
    induction r with
    | nil => exact D.add (.refl x) .read rfl
    | cons a r ih => exact D.add ih (.denominator a) rfl
  let b (r : List Bool) : D.Frame := ⟨.top,n,m+r.length,v.length+1,bits r++bits v,w,D.blank⟩
  have hb (r) : D.Walk x (b r) (1+v.length+1+r.length) := by
    induction r with
    | nil => exact D.add (hd v) .next rfl
    | cons a r ih => exact D.add ih (.numerator a) rfl
  let y (j : ℕ) : D.Frame := ⟨.tally,n,m+u.length,v.length+1+j,rational s u v,w,D.blank⟩
  have hy (j) : D.Walk x (y j) (1+v.length+1+u.length+j) := by
    induction j with
    | zero =>
      obtain ⟨a,r,he⟩ := List.exists_cons_of_ne_nil hu
      have h' := D.add (hb r) (.close a s) rfl
      unfold y
      rw [he]
      exact h'
    | succ j ih => exact D.add ih .tally rfl
  let j := m+u.length-(v.length+1)
  refine ⟨_,_,?_,hy j,⟨rfl,?_,D.last_stk _⟩⟩
  · simp only [rational,bits,List.length_append,List.length_cons,List.length_nil,List.length_map]
    unfold j
    omega
  change m+u.length = v.length+1+j
  unfold j; omega

def time (l m t : ℕ) := let B := l+m+t*D.bound
  m+1+l+1 + t*(B+1) + (m+2*B+4)

theorem witness {s : Bool} {u v : List Bool} {m : ℕ} (hu : u ≠ [])
    (hv : v.length < m+u.length) {l : List Letter} {t T}
    (hr : D.run (l++List.replicate m none) t = some (D.last (rational s u v))) (ht : t ≤ T) :
    ∃ k ≤ D.time l.length m T, D.reader.Solves (D.code l) k := by
  let B := l.length + m + T*D.bound
  have hB : (l++List.replicate m (none : Letter)).length + t*D.bound ≤ B := by
    simp only [List.length_append,List.length_replicate,B]
    gcongr
  have hh := D.simulate hr hB (D.code l) m l
  have h₀ := (D.start l m).trans hh
  obtain ⟨z,k,hk,hw,hy⟩ := D.close hu hv (s := s) (D.code l) l
  refine ⟨_,?_,z,h₀.trans hw,hy⟩
  have hy := (D.space hr D.T.k₁).trans hB
  rw [D.last_stk,List.length_map] at hy
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
    (hk.trans (by change _ ≤ m+2*B+4; omega))

end Device

end Speed

end Attainable
end
