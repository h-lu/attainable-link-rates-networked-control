module

public import RateReview.Proofs.Branch.Answers

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Branch
open Effective Grid Wire Design Signal Storage Library Probe Guard

variable {g : Net} {S A : Type} {E : Screen S} {P n : ℕ} {p : Plant}

namespace Plan
variable {T : Tree g} (L : Plan T A P) (D : Law S A E) (f : ℕ → A) [Fintype A]

theorem computed (h : D.Plays f) (hr : Regular f) : (feed D f).Computed := by
  let := finCode A
  have ht : Computable (launch f) := by
    have hn : Computable (fun i : ℕ => i - 1) := by fun_prop
    apply (c_ite (P := fun i : ℕ => i=0) (by fun_prop) (.const none)
      ((Primrec.dom_finite (@some A)).to_comp.comp (hr.code.comp hn))).of_eq
    rintro (_|i) <;> simp [launch]
  exact ⟨(regular ht).pair (regular (show Computable phase by unfold phase; fun_prop)),
    (Law.view_regular h hr).comp (by fun_prop : Computable
      (fun z : ℕ × ℕ => (z.1-1,z.2-1)))⟩

omit [Fintype A] in
theorem bounded (h : D.Plays f) (hp : PeriodicTail (fun t => (f t,D.state f t))) :
    (feed D f).Bounded := by
  obtain ⟨⟨k,m,hm,ht⟩,l,hl⟩ := bounded_of h hp
  refine ⟨⟨k+1,m+m,by omega,fun t hi => ?_⟩,l+1,fun t i => ?_⟩
  · cases t with
    | zero => omega
    | succ t =>
      have he := (show (f (t+m+m),E.view (D.state f (t+m+m))) =
        (f t,E.view (D.state f t)) from (ht (t+m) (by omega)).trans (ht t (by omega)))
      have hh := Prod.mk.inj he
      have hh' : phase (t+m+m+1) = phase (t+1) := by
        unfold phase
        rw [show (t+m+m+1)%2 = (t+1)%2 by omega]
      simp only [feed,schedule,launch,Nat.succ_add,← Nat.add_assoc,hh',hh.1,hh.2,Nat.succ_sub_one]
  · change E.view (D.state f (t-1)) (min i (l+1)-1) = _
    rw [show min i (l+1)-1 = min (i-1) l by omega]
    exact hl _ _

end Plan

variable {T : Tree g}

def extend {H I : Type} [Fintype I] (C : Program (Option A) H I) :
    Program (U g A E P) H I := fun x => C x.z.1

theorem extended {H I : Type} [Fintype I] (C : Program (Option A) H I) (n)
    (u : ℕ → U g A E P) (h) (t) :
    (extend C).high n u h t = C.high n (fun i => (u i).z.1) h t := by
  induction t with
  | zero => rfl
  | succ i ih => rw [Program.high,Program.high,ih]; rfl

end Branch

end Attainable
end
