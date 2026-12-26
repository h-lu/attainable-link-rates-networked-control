module

public import RateReview.Proofs.Queue.Law

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Queue
open Effective Grid Relay Token

variable {i j k l m n a b t h q r N : ℕ} {x y : Symbol}
    {T : ℕ × List ℕ → Prop} {X : Kind} {w v : Trace}

variable {p : ℕ → ℕ} {e : ℕ → Event Symbol}

variable {M : Mission Symbol} (D : M.Solver)

variable {A Y : Type} [Fintype A] [Primcodable A] [Primcodable Y]

theorem finite_choice (a₀ : A) {P : Y × A → Prop} (hP : ComputablePred P) :
    ∃ F : Y → A, Computable F ∧ ∀ y, (∃ a, P (y,a)) → P (y,F y) := by
  let pick (s : Finset A) := if h : s.Nonempty then h.choose else a₀
  let F : Y → A := fun l => pick (Finset.univ.filter (fun a => P (l,a)))
  have hF : Computable F := by
    let g (l : Y) (a : A) := decide (P (l,a))
    have hg : ∀ a, Computable (fun l => g l a) := fun a => hP.decide.comp (.pair .id (.const a))
    let R := fun l : Y => (Finset.univ : Finset A).filter (fun a => g l a = true)
    let := finCode (Finset A)
    have hr (s : Finset A) :
        Computable (fun l => s.filter (fun a => g l a = true)) := by
      induction s using Finset.induction_on with
      | empty => simp; exact .const _
      | insert a s ha ih =>
        have hx := (Primrec.dom_finite fun z : Bool × Finset A =>
          if z.1 then insert a z.2 else z.2).to_comp
        exact (hx.comp ((hg a).pair ih)).of_eq fun l => by rw [Finset.filter_insert]
    have hout : Computable (fun l => pick (R l)) :=
      (Primrec.dom_finite pick).to_comp.comp (hr _)
    exact hout.of_eq fun l => by simp [R,F,g]
  refine ⟨F,hF,?_⟩
  rintro y ⟨a,ha⟩
  unfold F pick
  split
  · next h => exact (Finset.mem_filter.mp h.choose_spec).2
  next hn => exact (hn ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩).elim

omit [Fintype A] in
theorem recur {u : Y → ℕ → A} {step : Y × ℕ × A → A}
    (h : Computable step) (h₀ : Computable fun y => u y 0)
    (he : ∀ y i, u y (i+1) = step (y,i,u y i)) :
    Computable (fun z : Y × ℕ => u z.1 z.2) := by
  apply (Computable.nat_rec (h := fun z p => step (z.1,p)) .snd (h₀.comp .fst)
    (h.comp (.pair (Computable.fst.comp .fst) .snd))).of_eq
  rintro ⟨y,t⟩
  dsimp only
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [he y t]
    exact congrArg (fun x => step (y,t,x)) ih

theorem unique {P : (ℕ × List A) × A → Prop} {u : ℕ → ℕ → A} (hP : ComputablePred P)
    (hp : ∀ y i a, P ((y,initial (u y) i),a) ↔ a = u y i) :
    Regular fun z : ℕ × ℕ => u z.1 z.2 := by
  obtain ⟨F,hF,hh⟩ := finite_choice (u 0 0) hP
  have he (y i : ℕ) : F (y,initial (u y) i) = u y i :=
    (hp y i _).mp (hh _ ⟨_,(hp y i _).mpr rfl⟩)
  have hi : Computable (fun z : ℕ × ℕ => initial (u z.1) z.2) := by
    have ha : Primrec (fun z : List A × A => z.1 ++ [z.2]) := by fun_prop
    apply recur (u := fun y i => initial (u y) i) (step := fun z => z.2.2 ++ [F (z.1,z.2.2)])
      (ha.to_comp.comp (.pair (Computable.snd.comp .snd) (hF.comp (.pair .fst (Computable.snd.comp .snd)))))
      (.const [])
    intro y i
    rw [initial_succ,he]
  exact regular ((hF.comp (.pair .fst hi)).of_eq fun z => he _ _)

end Queue

end Attainable
end
