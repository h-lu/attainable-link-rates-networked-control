module

public import RateReview.Proofs.Speed.Motion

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

theorem one : Form D.feature (fun _ => 1) := coordinate D.feature none
theorem val_n : Form D.feature (fun x => (x.n : ℤ)) := coordinate D.feature (some (.inr (.inl 0)))
theorem val_a : Form D.feature (fun x => (x.a : ℤ)) := coordinate D.feature (some (.inr (.inl 1)))
theorem val_b : Form D.feature (fun x => (x.b : ℤ)) := coordinate D.feature (some (.inr (.inl 2)))
theorem val_tape : Form D.feature (fun x => (D.code x.tape : ℤ)) :=
  coordinate D.feature (some (.inr (.inl 3)))
theorem val_phase (p : D.Phase) : Form D.feature (fun x => if x.p = p then 1 else 0) :=
  coordinate D.feature (some (.inl p))
theorem val_main (k) : Form D.feature (fun x => (serial (x.main k) : ℤ)) :=
  coordinate D.feature (some (.inr (.inr (false,k))))
theorem val_temp (k) : Form D.feature (fun x => (serial (x.temp k) : ℤ)) :=
  coordinate D.feature (some (.inr (.inr (true,k))))

theorem incr {f : D.Frame → ℕ} (h : Form D.feature (fun x => (f x : ℤ))) :
    Form D.feature (fun x => ((f x + 1 : ℕ) : ℤ)) := (h.add D.one).of_eq fun _ => by simp

theorem val_serial {Y : Type} [Fintype Y] {f : D.Frame → List Y}
    (h : Form D.feature (fun x => (serial (f x) : ℤ))) (l : List Y) :
    Form D.feature (fun x => (serial (l++f x) : ℤ)) :=
  ((D.one.constant (serial l)).add (h.scale ((radix Y : ℤ)^l.length))).of_eq
    fun x => by simp [append]

theorem val_add (l : List Letter) :
    Form D.feature (fun x => (D.code (l++x.tape) : ℤ)) := by
  simpa only [code,List.map_append] using
    D.val_serial (f := fun x => x.tape.map D.output.symm) D.val_tape (l.map D.output.symm)

theorem val_extend (a k) :
    Form D.feature (fun x => (serial (D.extend a x.main k) : ℤ)) := by
  by_cases h : k = D.T.k₀
  · subst k
    simp only [extend,Function.update_self]
    exact D.val_serial (D.val_main _) [D.input.symm a]
  simpa only [extend,Function.update_of_ne h] using D.val_main k

theorem val_put (t k) :
    Form D.feature (fun x => (serial (D.put t x.temp k) : ℤ)) := by
  unfold put
  cases t k with
  | none => exact D.val_temp k
  | some a => exact D.val_serial (D.val_temp k) [a]

theorem val_tick (a i) : Form D.feature (fun x => D.feature (D.tick a x) i) := by
  rcases i with _ | (p|j|⟨(_|_),k⟩)
  · exact D.one
  · cases a <;> simp only [feature,tick] <;> first | exact D.val_phase p | exact D.one.constant (if (_ : D.Phase) = p then 1 else 0)
  · fin_cases j
    · cases a <;> exact D.val_n
    · cases a <;> first | exact D.val_a | exact D.incr D.val_a
    · cases a <;> first | exact D.val_b | exact D.incr D.val_b | exact D.one.constant 1
    · cases a with
      | letter a => exact D.val_add [a]
      | read => exact D.one.constant (D.code [none])
      | denominator a | numerator a => exact D.val_add [some a]
      | next => exact D.val_add [none]
      | close a s => exact D.val_add [some s,some a]
      | _ => exact D.val_tape
  · cases a with
    | more => exact D.val_extend none k
    | letter a => exact D.val_extend a k
    | apply w => exact D.val_serial (D.val_temp k) ((D.after w).stk k)
    | _ => exact D.val_main k
  · cases a with
    | write _ t => exact D.val_put t k
    | apply => exact D.one.constant 0
    | _ => exact D.val_temp k

theorem val_load (i) : Form D.feature (fun x => D.feature (D.load x) i) := by
  rcases i with _ | (p|j|⟨(_|_),k⟩)
  · exact D.one
  · exact D.val_phase p
  · fin_cases j
    · exact D.incr D.val_n
    · exact D.val_a
    · exact D.val_b
    · exact D.val_tape
  · exact D.val_main k
  · exact D.val_temp k

end Device

end Speed

end Attainable
end
