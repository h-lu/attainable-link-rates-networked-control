module

public import RateReview.Proofs.Merge.Demand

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


def index (C : Clock) (j : ℕ) := if j=0 then 0 else rank C (j-1)+1

def feed (C : Clock) (D : Law S A E) (f : ℕ → A) : Feed (Tick C A) (View E.X) where
  word := stream C f
  view t j := E.view (D.state f (rank C t)) (index C j)

theorem c_fin {l : ℕ} {p : ℕ → Fin l} (h : Primrec fun t => (p t).val) :
    Computable p := by
  obtain ⟨g,hg,he⟩ := Rates.c_choose (p 0) (R := fun t i => (p t).val=i.val)
    ((Primrec.eq.comp (h.comp .fst) (Primrec.fin_val.comp .snd)).computablePred) (fun t => ⟨p t,rfl⟩)
  exact hg.of_eq fun t => Fin.ext (he t).symm

theorem p_rank (C : Clock) : Primrec (rank C) := by unfold rank; fun_prop

theorem p_index (C : Clock) : Primrec (index C) := by
  unfold index rank
  fun_prop

theorem stream_regular [Fintype A] (C : Clock) (hr : Regular f) : Regular (stream C f) := by
  let := finCode A
  let := finCode (Tick C A)
  have ht : Computable (Branch.launch f) := by
    have hn : Computable (fun i : ℕ => i - 1) := by fun_prop
    apply (c_ite (P := fun i : ℕ => i=0) (by fun_prop) (.const none)
      ((Primrec.dom_finite (@some A)).to_comp.comp (hr.code.comp hn))).of_eq
    rintro (_|i) <;> simp [Branch.launch]
  let j (t) : Fin C.boot := ⟨min t (C.boot-1),by have := C.initial; omega⟩
  have hj : Computable j := c_fin (by simp only [j]; fun_prop)
  have hp : Computable (pos C) := c_fin (by simp only [pos]; fun_prop)
  have hrow := (Primrec.dom_finite (fun z : Fin C.span × A × Option A =>
    Tick.row z.1 z.2.1 z.2.2)).to_comp.comp
      (hp.pair ((hr.code.pair ht).comp (p_rank C).to_comp))
  apply Grid.regular
  apply (c_ite (P := fun t => t < C.boot) (by fun_prop)
    ((Primrec.dom_finite (@Tick.wait C A)).to_comp.comp hj) hrow).of_eq
  intro t
  unfold stream
  split
  · next h => simp [j,min_eq_left (show t ≤ C.boot-1 by omega)]
  · simp

theorem computed [Fintype A] (C : Clock) (h : D.Plays f) (hr : Regular f) :
    (feed C D f).Computed :=
  ⟨stream_regular C hr,(Law.view_regular h hr).comp
    (((p_rank C).to_comp.comp .fst).pair ((p_index C).to_comp.comp .snd))⟩

theorem le_rank (h : base C i ≤ t) : i ≤ rank C t := by
  rw [rank,Nat.le_div_iff_mul_le C.pos]
  unfold base at h
  omega

theorem view (C : Clock) (D : Law S A E) (f : ℕ → A) (i) (l : Fin C.span) :
    (feed C D f).view (base C i+l.val) = E.view (D.state f i) ∘ index C := by
  simp only [feed,(rank_pos C i l).1]
  rfl

theorem bounded (C : Clock) (h : D.Plays f)
    (hp : PeriodicTail (fun t => (f t,D.state f t))) : (feed C D f).Bounded := by
  obtain ⟨⟨k,m,hm,ht⟩,l,hl⟩ := bounded_of h hp
  refine ⟨⟨base C (k+1),m*C.span,Nat.mul_pos hm C.pos,fun t hi => ?_⟩,
    base C l+1,fun t j => ?_⟩
  · have hh := le_rank hi
    have hb : C.boot ≤ t := le_trans (Nat.le_add_right _ _) hi
    dsimp only
    rw [Frame.split hb]
    generalize rank C t = i at *
    generalize pos C t = a
    rw [show base C i+a.val+m*C.span=base C (i+m)+a.val by unfold base; rw [Nat.add_mul]; omega,
      view,view]
    change (stream C f _,_) = (stream C f _,_)
    rw [block C f _ _,block C f _ _]
    have hx : (f (i+m),E.view (D.state f (i+m))) = (f i,E.view (D.state f i)) := ht i (by omega)
    have he : Branch.launch f (i+m) = Branch.launch f i := by
      cases i with
      | zero => omega
      | succ i =>
        rw [Nat.succ_add,Branch.launch,Branch.launch]
        exact congrArg some (congrArg Prod.fst (ht i (by omega)))
    rw [(Prod.mk.inj hx).1,(Prod.mk.inj hx).2,he]
  · rcases le_or_gt j (base C l+1) with hj|hj
    · rw [min_eq_left hj]
    rw [min_eq_right hj.le]
    have hlarge (j) (hj : base C l+1 ≤ j) : l ≤ index C j := by
      rw [index,ite_eq_right (by omega)]
      exact (le_rank (show base C l ≤ j-1 by omega)).trans (Nat.le_succ _)
    change E.view (D.state f (rank C t)) (index C _) =
      E.view (D.state f (rank C t)) (index C _)
    have he (j) (hj : base C l+1 ≤ j) :
        E.view (D.state f (rank C t)) l = E.view (D.state f (rank C t)) (index C j) :=
      (min_eq_right (hlarge _ hj)) ▸ hl (rank C t) (index C j)
    exact (he _ le_rfl).symm.trans (he _ hj.le)

end Merge

end Attainable
end
