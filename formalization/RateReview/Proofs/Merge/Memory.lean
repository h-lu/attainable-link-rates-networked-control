module

public import RateReview.Proofs.Merge.Privacy

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Merge
open Effective Grid Wire Design Signal Library Probe Attainable.Frame

variable {g : Net} {p : Plant} {s : Protocol p} {e : Link g} {t k i j n m N : ℕ}
    {r r' : Inputs g (K g)}


abbrev Cache (d : ℕ) (U : Type) := Fin (d+1) → Option (U × Bool)
abbrev Joint (g : Net) (d : ℕ) (U : Type) := Wire.Joint g (K g) U (Cache d U)

variable {d : ℕ} {U : Type} [Fintype U] {u : Moves g U} {v : Site g}
    {fresh : U → Bool} {accept : Joint g d U → Prop}

def lag (h : Cache d U) (i : ℕ) := if hi : i ≤ d then h ⟨i,Nat.succ_le_succ hi⟩ else none

def push (a : U) (h : Cache d U) (l : Letter (K g)) : Cache d U :=
  fun i => if i.val=0 then some (a,l none) else lag h (i.val-1)

def saved (y : Joint g d U) (v : Site g) (i : ℕ) :=
  lag (push (y v).1 (y v).2.1 (y v).2.2) i

def observer (fresh : U → Bool) (accept : Joint g d U → Prop) :
    Check g (K g) U (Cache d U) where
  init _ _ := none
  clear _ := fresh
  step _ := push
  depth := some d
  accept := accept

omit [Fintype U] in
theorem now (a : U) (h : Cache d U) (l : Letter (K g)) :
    lag (push a h l) 0 = some (a,l none) := by simp [lag,push]

omit [Fintype U] in
theorem prev (a : U) (h : Cache d U) (l : Letter (K g)) (hi : i+1 ≤ d) :
    lag (push a h l) (i+1) = lag h i := by rw [lag,dite_eq_left hi]; simp [push]

theorem saved_eq (T : Check g (K g) U (Cache d U)) (hs : ∀ v, T.step v = push)
    (hd : T.depth = some d) (he : i ≤ d)
    (hc : ∀ k, t < k → k ≤ t+i → T.clear v (u k v) = false) :
    saved (T.record r u (t+i)) v i = some (u t v,r t v none) := by
  let D := T.watch
  have hh : ∀ l : D.Layer, i ≤ l.val →
      lag (D.trace r u (t+i+1) v l) i = some (u t v,r t v none) := by
    induction i with
    | zero =>
      intro l _
      simp only [Monitor.trace]
      erw [show D.step v = push from hs _,now]
    | succ i ih =>
      intro l hl
      have hr : D.restart v (u (t+(i+1)) v) = false := hc _ (by omega) le_rfl
      let m : D.Layer := ⟨l.val-1,by have := l.isLt; omega⟩
      have hp : D.source v (u (t+(i+1)) v) l = some m := by
        rw [Monitor.source,hr,ite_eq_right (by decide),Monitor.pred,
          ite_eq_right (show D.depth ≠ none by rw [show D.depth=some d from hd]; simp),
          dite_eq_left (by omega)]
      simp only [Monitor.trace]
      erw [show D.step v = push from hs _,prev _ _ _ he,Monitor.prior,hp]
      exact ih (by omega) (fun k h h' => hc k h (by omega)) m (by unfold m; simp; omega)
  have htop : i ≤ D.top.val := by change i ≤ T.depth.getD 0; rw [hd]; exact he
  have h := hh D.top htop
  simp only [Monitor.trace] at h
  erw [show D.step v = push from hs _] at h
  exact h

def Clean (y : Joint g d U) := ∀ v i a, saved y v i ≠ some (a,true)

theorem clean (T : Check g (K g) U (Cache d U)) (hs : ∀ v, T.step v = push)
    (hi : ∀ v j, T.init v j = none) (hr : ∀ i v, r i v none = false) :
    Clean (T.record r u t) := by
  let D := T.watch
  intro v i a
  have hh (n) (l : D.Layer) (j : Fin (d+1)) : D.trace r u n v l j ≠ some (a,true) := by
    induction n generalizing j l with
    | zero => simp only [Monitor.trace]; erw [show D.init v j = none from hi _ _]; simp
    | succ n ih =>
      simp only [Monitor.trace]
      erw [show D.step v = push from hs _,push]
      split
      · simp [hr]
      erw [lag]
      split
      · erw [Monitor.prior]
        cases D.source v (u n v) l with
        | none =>
          simp only [Option.map_none,Option.getD_none]
          rw [show D.init v = _ from funext (hi v)]
          simp
        | some m => exact ih _ _
      simp
  rw [saved,lag]
  split
  · next h =>
    have h' := hh (t+1) D.top ⟨i,Nat.succ_le_succ h⟩
    simp only [Monitor.trace] at h'
    erw [show D.step v = push from hs _] at h'
    exact h'
  simp

omit [Fintype U] in
theorem clean_bit {y : Joint g d U} (h : Clean y) {a b}
    (he : saved y v i = some (a,b)) : b = false := by
  cases b
  · rfl
  exact (h _ _ _ he).elim

end Merge

end Attainable
end
