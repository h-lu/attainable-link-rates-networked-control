module

public import RateReview.Proofs.Score.Forms

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Score
open Relation


def Op.bound : Op → ℕ
  | .skip => 0
  | .test i j => i + j
  | .put _ a _ => a.getD 0

def Chart.width (C : Chart) := (∑ a, (C.act a).bound) + 1

theorem width_pos (C : Chart) : 0 < C.width := Nat.succ_pos _
theorem width_bound (C : Chart) (a : C.A) : (C.act a).bound < C.width :=
  Nat.lt_succ_of_le (Finset.single_le_sum (f := fun a => (C.act a).bound)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

abbrev Axis (C : Chart) := Option (C.Q ⊕ Fin C.width)
abbrev Entry (C : Chart) := Option (Axis C × Axis C)

variable {C : Chart}

def v (x : Data C) : Axis C → ℤ
  | none => 1
  | some (.inl q) => flag q x
  | some (.inr i) => x.s i

def lift (x : Data C) : Entry C → ℤ := quad v Data.error x

theorem form_one (C : Chart) : Form (v (C := C)) fun _ => 1 := coordinate _ none

theorem form_flag (q : C.Q) : Form (v (C := C)) (flag q) := coordinate (v (C := C)) (some (.inl q))

theorem form_reg {i : ℕ} (hi : i < C.width) : Form v (fun x : Data C => (x.s i : ℤ)) :=
  coordinate (v (C := C)) (some (.inr ⟨i,hi⟩))

theorem form_error (C : Chart) : Form (lift (C := C)) Data.error := error_form _ _

theorem form_result (C : Chart) : Form (lift (C := C)) result :=
  ((((form_flag (C := C) C.stop).scale 2).sub (form_one C)).lift (form_one C)).sub
    ((form_error C).scale 2)

theorem form_move (a : Op) (ha : a.bound < C.width) (i : Fin C.width) :
    Form v (fun x : Data C => ((a.step x.s i : ℕ) : ℤ)) := by
  cases a with
  | skip => exact form_reg i.isLt
  | test => exact form_reg i.isLt
  | put k b d =>
    unfold Op.step
    by_cases h : i.val = k
    · subst k
      simp only [Function.update_self,Nat.cast_add]
      refine Form.add ?_ ((form_one C).constant _)
      cases b with
      | none => simpa [val] using form_zero (v (C := C))
      | some j => exact form_reg (i := j) ha
    · simp only [Function.update_of_ne h]
      exact form_reg i.isLt

theorem form_loss (a : Op) (ha : a.bound < C.width) :
    Form lift (fun x : Data C => a.loss x.s) := by
  cases a with
  | skip => exact form_zero _
  | put => exact form_zero _
  | test i j =>
    change i+j < C.width at ha
    exact ((form_reg (i := i) (C := C) (by omega)).sub (form_reg (i := j) (by omega))).square

theorem form_tick (a : C.A) (i : Axis C) : Form v (fun x : Data C => v (tick x a) i) := by
  rcases i with _ | (q|j)
  · exact form_one C
  · exact (form_one C).constant (if C.dst a = q then 1 else 0)
  · exact form_move _ (width_bound C a) j

theorem lift_tick (a : C.A) (i : Entry C) :
    Form lift (fun x : Data C => lift (tick x a) i) := by
  rcases i with _ | ⟨i,j⟩
  · exact ((form_error C).add (((form_one C).sub (form_flag (C.src a))).lift
      (form_one C))).add (form_loss _ (width_bound C a))
  · exact (form_tick a i).times (form_tick a j)

theorem form_load (i : Axis C) : Form v (fun x : Data C => v (load x) i) := by
  rcases i with _ | (q|j)
  · exact form_one C
  · exact form_flag q
  · exact form_move (.put 0 (some 0) 1) (width_pos C) j

theorem lift_load (i : Entry C) :
    Form lift (fun x : Data C => lift (load x) i) := by
  rcases i with _ | ⟨i,j⟩
  · exact form_error C
  · exact (form_load i).times (form_load j)

end Score

end Attainable
end
