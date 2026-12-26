module

public import RateReview.Proofs.Library.Scheme

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Library
open Effective Grid Wire Automata Design Signal

variable {g : Net} {X V K U : Type} [Fintype K] [Fintype U] [Nonempty U]
  {P : ℕ} {p : Plant}

theorem pr_action [Primcodable U] : Primrec (action U) := by
  have hr : (range (fun a : ℕ => min a (Size U))).Finite :=
    (finite_Iic (Size U)).subset (by rintro _ ⟨a,rfl⟩; exact min_le_right a (Size U))
  apply (primrec_lookup (by fun_prop) hr (action U)).of_eq
  intro a
  rcases le_or_gt a (Size U) with ha|ha
  · rw [min_eq_left ha]
  · simp [min_eq_right ha.le,action,ha.not_gt]

variable (w : Channel g K U P p) {s : Protocol p} (v : Site g)

theorem regular_fixed (h : Algorithmic s) : Regular (w.fixed s v) := by
  let := finCode U
  have hl : Primrec (fun t => initial (fun _ => (0 : Mail p)) (t+1)) := by
    unfold initial
    fun_prop
  exact regular (pr_action.to_comp.comp ((h.2.2 _).comp hl.to_comp))

theorem periodic_fixed (h : FiniteState s) : PeriodicTail (w.fixed s v) := by
  let f (t : ℕ) := s.act (w.site.symm v) (initial (fun _ => 0) (t+1))
  suffices hf : ClockMachine f from period_map hf.periodic (action U)
  obtain ⟨m,q,step,out,he⟩ := h.2.2 (w.site.symm v)
  let δ (s : Fin m) := step s (cleanMail p 0)
  apply clock_rep (δ q) δ out
  intro i
  rw [show f i = _ from he _]
  apply congrArg out
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [initial_succ,List.map_append,List.foldl_append,ih,Function.iterate_succ_apply']
    rfl

end Library

end Attainable
end
