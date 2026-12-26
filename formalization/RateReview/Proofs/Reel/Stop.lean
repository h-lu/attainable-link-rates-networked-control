module

public import RateReview.Proofs.Reel.Attach
public import RateReview.Proofs.Wire.Timer

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Reel
open Effective Score Grid Relay

variable {Y A S : Type} {E : Screen S}

theorem turning (w : Word Y) : (turn w).length ≤ w.length := by
  rcases w with _|⟨⟨_|_,_⟩,_⟩ <;> simp [turn]

theorem still {z : ℕ → Edit Y} {i t} (h : ∀ j < t, z (i+j) = .idle) :
    state z (i+t) = (turn^[t] (state z i).1,(state z i).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc,state,h t (by omega),ih (fun j hj => h j (by omega)),
      Function.iterate_succ_apply']
    rfl

theorem fin_words [Finite Y] (k : ℕ) : {w : Word Y | w.length ≤ k}.Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((Set.finite_singleton []).union <| ((finite_univ (α := Mark Y)).prod ih).image
      (fun z => z.1::z.2)).subset ?_
    rintro (_|⟨y,l⟩) h
    · exact .inl rfl
    exact Or.inr ⟨(y,l),⟨mem_univ _,Nat.le_of_succ_le_succ h⟩,rfl⟩

theorem periodic_run [Finite Y] (w : Word Y) : PeriodicTail (fun t => turn^[t] w) := by
  let D := {l : Word Y | l.length ≤ w.length}
  let : Finite D := fin_words w.length
  have hh (i) : turn^[i] w ∈ D := by
    induction i with
    | zero => exact Nat.le_refl w.length
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (turning _).trans ih
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨turn^[i] w,hh i⟩ : D))
  have hex : ∃ a b, a < b ∧ turn^[a] w = turn^[b] w := by
    rcases hne.lt_or_gt with h|h
    · exact ⟨i,j,h,congrArg Subtype.val he⟩
    exact ⟨j,i,h,congrArg Subtype.val he.symm⟩
  obtain ⟨a,b,hab,he⟩ := hex
  refine ⟨a,b-a,by omega,fun t ht => ?_⟩
  dsimp only
  rw [show t+(b-a) = t-a+b by omega, Function.iterate_add_apply,← he,
    ← Function.iterate_add_apply,Nat.sub_add_cancel ht]

theorem periodic_state [Finite Y] {z : ℕ → Edit Y} {k}
    (h : ∀ i ≥ k, z i = .idle) : PeriodicTail (state z) := by
  obtain ⟨a,d,hd,he⟩ := periodic_run (state z k).1
  refine ⟨k+a,d,hd,fun t ht => ?_⟩
  have hh (t) := still (z := z) (i := k) (t := t) (fun j _ => h _ (by omega))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
  rw [Nat.add_assoc,hh,hh,show turn^[t+d] _ = _ from he t (by omega)]

theorem frozen [Fintype Y] {D : Law S A E} {e : A → Edit Y} {u : ℕ → A} {k}
    (h : ∀ i ≥ k, u i = u k ∧ D.state u i = D.state u k ∧ e (u i) = .idle) :
    PeriodicTail (fun t => (emit e u t,(law D e).state (emit e u) t)) := by
  obtain ⟨a,d,hd,he⟩ := periodic_state (z := e ∘ u) (k := k) (fun i hi => (h i hi).2.2)
  refine ⟨max k a,d,hd,fun t ht => ?_⟩
  simp only [position]
  change ((u (t+d), (state (e ∘ u) (t+d)).1.head?),D.state u (t+d),state (e ∘ u) (t+d)) =
    ((u t,(state (e ∘ u) t).1.head?),D.state u t,state (e ∘ u) t)
  rw [he t (by omega),(h (t+d) (by omega)).1,(h t (by omega)).1,
    (h (t+d) (by omega)).2.1,(h t (by omega)).2.1]

end Reel

end Attainable
end
