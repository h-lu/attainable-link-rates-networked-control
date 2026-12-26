module

public import RateReview.Proofs.Grid.Record

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Grid
open Effective Score


namespace Law
variable {S A : Type} {E : Screen S} (D : Law S A E) {u : ℕ → A} {t : ℕ}


variable [Fintype A] [Primcodable A] [Primcodable E.X] [Primcodable (View E.X)]

omit [Fintype A] [Primcodable A] in
theorem pr_cell :
    Primrec fun z : List E.X × ℕ => atCell (E := E) z.1 z.2 := by
  let f : Bool × E.X × E.X × E.X → View E.X :=
    fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩
  have hf : Primrec f := Primrec.dom_finite _
  let b (z : List E.X × ℕ) :=
    (decide (z.2=0),if z.2=0 then E.blank else z.1.getD (z.2-1) E.blank,
      z.1.getD z.2 E.blank,z.1.getD (z.2+1) E.blank)
  have hb : Primrec b := by unfold b; fun_prop
  exact hf.comp hb

omit [Primcodable (View E.X)] in
theorem pr_row : Primrec D.row := by
  let := finCode (View E.X)
  have hs : Primrec (fun z : A × View E.X => D.step z.1 z.2) := Primrec.dom_finite _
  have hv := pr_cell (E := E)
  unfold row extend initial
  fun_prop

omit [Primcodable E.X] [Primcodable (View E.X)] in
theorem pr_next : PrimrecPred fun z : List A × A => D.next z.1 z.2 := by
  let := finCode E.X
  let := finCode (View E.X)
  have hs : PrimrecPred (fun z : A × View E.X => D.accept z.1 z.2) :=
    ⟨inferInstance,Primrec.dom_finite _⟩
  have hr := D.pr_row
  have hv := pr_cell (E := E)
  unfold next
  fun_prop

variable {D}

omit [Primcodable A] [Primcodable E.X] [Primcodable (View E.X)] in
theorem view_regular (h : D.Plays u) (hu : Regular u) :
    Regular fun z : ℕ × ℕ => E.view (D.state u z.1) z.2 := by
  let := finCode A
  let := finCode E.X
  let := finCode (View E.X)
  apply regular
  have hi := Slow.c_initial (f := fun _ : ℕ => u) Computable.id (hu.code.comp .snd)
  exact ((pr_cell (E := E)).to_comp.comp
    ((D.pr_row.to_comp.comp (hi.comp .fst)).pair .snd)).of_eq fun z =>
      (h.through z.1).view z.2

omit [Primcodable E.X] [Primcodable (View E.X)] in
theorem unique {P : List A × A → Prop} (hP : ComputablePred P)
    (hp : ∀ i a, P (initial u i,a) ↔ a = u i) :
    Regular u := by
  let pick (s : Finset A) := if h : s.Nonempty then h.choose else u 0
  let F : List A → A := fun l =>
    pick (Finset.univ.filter (fun a => P (l,a)))
  have hF : Computable F := by
    let g (l : List A) (a : A) := decide (P (l,a))
    have hg : ∀ a, Computable (fun l => g l a) := fun a => hP.decide.comp (.pair .id (.const a))
    let R := fun l : List A => (Finset.univ : Finset A).filter (fun a => g l a = true)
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
  have he (i : ℕ) : F (initial u i) = u i := by
    unfold F pick
    split
    · next h => exact (hp i _).mp (Finset.mem_filter.mp h.choose_spec).2
    · next hn => exact (hn ⟨u i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp i _).mpr rfl⟩⟩).elim
  have hi : Computable (fun t => initial u t) := by
    have ha : Primrec (fun z : List A × A => z.1 ++ [z.2]) := by fun_prop
    apply c_rec (step := fun z => z.2 ++ [F z.2])
      (ha.to_comp.comp (.pair .snd (hF.comp .snd)))
    intro i
    rw [initial_succ,he]
  exact regular ((hF.comp hi).of_eq he)

end Law

end Grid

end Attainable
end
