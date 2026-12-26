module

public import RateReview.Proofs.Merge.Scheme

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}

variable {S A : Type} {E : Screen S} {D : Law S A E} {C : Clock}
    {F : Join g} {z : ℕ → Tick C A} {f : ℕ → A} {a : A} {x : Option A}
    {b : Bool} {l : Fin C.span}

variable {L : Load F C E A} {u : Moves g (Label g C A)}
  {y : Joint g (depth C) (Label g C A)} {q : Tick C A}

namespace Load

variable (L : Load F C E A) (D : Law S A E) (f : ℕ → A) (r : Inputs g (K g))

theorem waiting (e : Link g) (ht : t ≤ C.boot) :
    (L.sent D f r e t).1 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sent_update,early f ht,ih (by omega)]
    rw [mark,decide_eq_false (show ¬(Tick.wait (C:=C) (A:=A) ⟨t,ht⟩).fires from not_false)]
    rfl

theorem hold (e : Link g) (i j : ℕ) (hj : j < C.span) :
    (L.sent D f r e (base C i+j+1)).1 = (L.sent D f r e (base C i+1)).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sent_update,block C f i ⟨j+1,hj⟩,← Nat.add_assoc,ih (by omega)]
    simp [Probe.update,mark,Tick.fires]

theorem index_at (i : ℕ) : index C (base C i+1) = i+1 := by
  have hh : rank C (base C i) = i := (rank_pos C i ⟨0,C.pos⟩).1
  simp [index,hh]

theorem cursor_start (b : Bool) (i : ℕ) :
    index C (L.sent D f r (F.port b) (base C i)).1 = cursor (queries F r C C.boot b) i := by
  induction i with
  | zero =>
    rw [waiting _ _ _ _ _ (by simp [base])]
    rfl
  | succ i ih =>
    rw [base_succ,show base C i+C.span=base C i+(last C).val+1 by have := end_eq C; omega,
      hold _ _ _ _ _ _ _ (last C).isLt,sent_update,
      show stream C f (base C i) = _ from block C f i ⟨0,C.pos⟩,cursor]
    simp only [mark,Tick.fires,decide_true,Bool.true_and]
    change index C (Probe.update (base C i) _ (queries F r C C.boot b i)) = _
    rw [Probe.update,Probe.update]
    split
    · exact index_at ..
    exact ih

theorem current (b : Bool) (i : ℕ) (l : Fin C.span) :
    (feed C D f).view (base C i+l.val)
      (L.sent D f r (F.port b) (base C i+l.val+1)).1 =
    answer D f (queries F r C C.boot b) i := by
  have hh := L.cursor_start D f r b (i+1)
  rw [base_succ,show base C i+C.span=base C i+(last C).val+1 by have := end_eq C; omega,
    hold _ _ _ _ _ _ _ (last C).isLt] at hh
  rw [view,Function.comp_apply,hold _ _ _ _ _ _ _ l.isLt,hh]
  rfl

variable [Fintype A] (w : Channel g (K g) (Label g C A) 2 p)

theorem gives (b : Bool) (i : ℕ) (j : Index E)
    (h : r (base C i+(j.val+1)) (F.node b) none = false) :
    received (F.port b) (L.run D f r w (base C i+(j.val+1)) F.sink) =
      encode E (answer D f (queries F r C C.boot b) i) j := by
  let t := base C i+(j.val+1)
  have hu : slot E (stream C f t) := by
    rw [show stream C f t = _ from block C f i (L.phase j)]; exact L.response ..
  have he : F.used (F.port b) := ⟨b,rfl⟩
  have hh := L.full D f r _ t (L.active _ (.inr hu) _ he)
  rw [F.common,result,ite_eq_left (show slot E (stream C f t) ∧ F.used (F.port b) ∧
    r t (src F.hg (F.port b)) none = false from ⟨hu,he,h⟩),
    show stream C f t = _ from block C f i (L.phase j)] at hh
  rw [received,reports]
  exact hh.trans ((L.correct j _ _ _).trans (congrArg (fun v => encode E v j)
    (L.current D f r b i (L.phase j))))

end Load

end Merge

end Attainable
end
