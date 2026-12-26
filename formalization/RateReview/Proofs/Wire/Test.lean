module

public import RateReview.Proofs.Wire.Channel

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Wire
open Design Effective Signal Storage


variable {g : Net} {K U Q : Type} [Fintype K] [Fintype U] [Fintype Q]

abbrev Joint (g : Net) (K U Q : Type) := Site g → U × Q × Letter K

structure Check (g : Net) (K U Q : Type) where
  init : Site g → Q
  clear : Site g → U → Bool
  step : Site g → U → Q → Letter K → Q
  depth : Option ℕ
  accept : Joint g K U Q → Prop

namespace Check
variable (T : Check g K U Q)

def watch : Monitor g U K where
  Q := Q
  J := {y : Joint g K U Q // ¬T.accept y}
  init := T.init
  restart := T.clear
  step := T.step
  bad j v a q k := (a,q,k) = j.val v
  depth := T.depth

def record (r : Inputs g K) (u : Moves g U) (t : ℕ) : Joint g K U Q :=
  fun v => (u t v, T.watch.prior (T.watch.trace r u t) v (u t v) T.watch.top, r t v)

theorem ok (r : Inputs g K) (u : Moves g U) (t : ℕ) :
    T.watch.OK r u t ↔ T.accept (T.record r u t) := by
  constructor
  · intro h
    by_contra ht
    obtain ⟨v,hv⟩ := h ⟨_,ht⟩
    exact hv rfl
  · intro h (j : {y // ¬T.accept y})
    by_contra! ht
    exact j.property ((show T.record r u t = j.val from funext ht) ▸ h)

theorem old (r : Inputs g K) (u : Moves g U) (v : Site g) :
    (T.record r u 0 v).2.1 = T.init v :=
  T.watch.prior_zero r u _ _ _

theorem latest (r : Inputs g K) (u : Moves g U) (v : Site g)
    (t : ℕ) (hc : T.clear v (u (t+1) v) = false) (hd : T.depth ≠ some 0) :
    ∃ q, (T.record r u (t+1) v).2.1 = T.step v (u t v) q (r t v) := by
  have hl : ∃ i, T.watch.source v (u (t+1) v) T.watch.top = some i := by
    rw [Monitor.source,show T.watch.restart _ _ = false from hc]
    simp only [Bool.false_eq_true,ite_false,Monitor.pred]
    by_cases h : T.depth = none
    · simp [show T.watch.depth = none from h]
    have he : 0 < T.watch.top.val := by
      change 0 < T.depth.getD 0
      cases he : T.depth <;> simp_all
      omega
    simp [show T.watch.depth ≠ none from h,he]
  obtain ⟨i,hi⟩ := hl
  simp only [record,Monitor.prior,hi,Option.map_some,Option.getD_some,Monitor.trace]
  exact ⟨_,rfl⟩

end Check

end Wire

end Attainable
end
