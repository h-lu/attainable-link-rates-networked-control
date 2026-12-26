module

public import RateReview.Proofs.Gauge.Update

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Gauge
open Effective Grid Storage Score Speed

variable {I J A C : Type} [Fintype I] [Fintype J] {n m k t N : ℕ}
variable {M : Meter I A} {P : Meter J C} {x : V I J} {l : List A} {r : List C}
    {u : ℕ → Op} {h : ℕ → H A C} {i j : ℕ} {δ : ℝ}


def Loaded (M : Meter I A) (P : Meter J C) (u : ℕ → Op) (n m i : ℕ) :=
  (∀ h, Both M P n m [] [] (X M P u h i)) ∧ (∀ t ≥ i, u t = .scan)

theorem inspect (hp : Through M P u δ N) (hd : 0 ≤ δ)
    (hl : Loaded M P u n m i) (ht : i+t < N) :
    M.SafeFor n t ∧ P.SafeFor m t := by
  constructor
  · intro l h
    let g : ℕ → H A C := fun j => .inl l[j-i]?
    have hx (k) (hk : k ≤ l.length) : Both M P n m (l.take k) [] (X M P u g (i+k)) := by
      induction k with
      | zero => simpa using hl.1 g
      | succ k ih =>
        rw [← Nat.add_assoc,X,Program.high,hl.2 _ (by omega),show g (i+k) = Sum.inl l[i+k-i]? from rfl,
          Nat.add_sub_cancel_left,List.getElem?_eq_getElem hk,program,List.take_succ_eq_append_getElem hk]
        exact (ih (by omega)).left_step (M.append _ _ _)
    have hh := hx l.length le_rfl
    rw [List.take_length] at hh
    have hq := hp g (i+l.length) (by omega)
    rw [X,Program.high,hl.2 _ (by omega),show g (i+l.length) = Sum.inl l[i+l.length-i]? from rfl,
      Nat.add_sub_cancel_left,List.getElem?_eq_none le_rfl] at hq
    exact hh.testL.mp (hq.trans (by linarith))
  intro l h
  let g : ℕ → H A C := fun j => .inr l[j-i]?
  have hx (k) (hk : k ≤ l.length) : Both M P n m [] (l.take k) (X M P u g (i+k)) := by
    induction k with
    | zero => simpa using hl.1 g
    | succ k ih =>
      rw [← Nat.add_assoc,X,Program.high,hl.2 _ (by omega),show g (i+k) = Sum.inr l[i+k-i]? from rfl,
        Nat.add_sub_cancel_left,List.getElem?_eq_getElem hk,program,List.take_succ_eq_append_getElem hk]
      exact (ih (by omega)).right_step (P.append _ _ _)
  have hh := hx l.length le_rfl
  rw [List.take_length] at hh
  have hq := hp g (i+l.length) (by omega)
  rw [X,Program.high,hl.2 _ (by omega),show g (i+l.length) = Sum.inr l[i+l.length-i]? from rfl,
    Nat.add_sub_cancel_left,List.getElem?_eq_none le_rfl] at hq
  exact hh.testR.mp (hq.trans (by linarith))

theorem scan_null (hx : data x = 0) (v) :
    let y := Step.high 0 x (program M P .scan v)
    data y = 0 ∧ y none ≤ 7 := by
  rcases v with ((_ | a)|(_ | c)) <;>
    simp [program,pushL,pushR,Storage.Row.act,hx,dot,Storage.zero,pair,Pi.zero_def]

def Reachable (M : Meter I A) (P : Meter J C) (n m : ℕ) (x : V I J) :=
  data x = 0 ∨ ∃ l r, Both M P n m l r x

theorem scan_valid (hh : ∀ t, M.SafeFor n t ∧ P.SafeFor m t)
    (hx : Reachable M P n m x) (v) :
    let y := Step.high 0 x (program M P .scan v)
    Reachable M P n m y ∧ y none ≤ 7 := by
  rcases hx with hz|⟨l,r,hx⟩
  · exact ⟨.inl (scan_null (M := M) (P := P) hz v).1,(scan_null hz v).2⟩
  rcases v with ((_ | a)|(_ | c))
  · exact ⟨.inl (by rw [program,Step.high_read,data_pair]),hx.testL.mpr
      ((hh l.length).1 l le_rfl)⟩
  · exact ⟨.inr ⟨_,_,hx.left_step (M.append n l a)⟩,by simp [program,pushL,pair]⟩
  · exact ⟨.inl (by rw [program,Step.high_read,data_pair]),hx.testR.mpr
      ((hh r.length).2 r le_rfl)⟩
  · exact ⟨.inr ⟨_,_,hx.right_step (P.append m r c)⟩,by simp [program,pushR,pair]⟩

theorem safe_after (hh : ∀ t, M.SafeFor n t ∧ P.SafeFor m t)
    (hl : Loaded M P u n m i) (ht : i ≤ t) : X M P u h (t+1) none ≤ 7 := by
  have hs (j) (hj : i ≤ j) : Reachable M P n m (X M P u h j) := by
    induction j,hj using Nat.le_induction with
    | base => exact .inr ⟨[],[],hl.1 h⟩
    | succ k hk ih =>
      rw [X,Program.high,hl.2 k hk]
      exact (scan_valid hh ih _).1
  rw [X,Program.high,hl.2 t ht]
  exact (scan_valid hh (hs _ ht) _).2

end Gauge

end Attainable
end
