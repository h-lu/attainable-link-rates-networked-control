module

public import RateReview.Proofs.Rates.Analytic

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Offerings
open Effective Grid Scroll Rhythm Gauge Speed Offer Ledger License Rates

variable {d : ℕ} {h β : ℚ} {K : Set (Vec d)} {x y z : Vec d} {p q : RatVec d}
    {i : Fin d} {j k n m : ℕ} {U : Set (Vec d)} {s en : Bool} {D E : RangeData d}
    {τ : Attainable.Row} {X : Kind}
    {I J A C : Type} [Fintype I] [Fintype J] {M : Meter I A} {P : Meter J C}
    {R T : Menu d} {a : ℕ → ℕ} {e : ℕ → Deal d} {f : Tape d} {B : Amount}

def live (e : ℕ → Deal d) (k : ℕ) := ∀ i < k, done (e i) = false

structure Show (M : Meter I A) (P : Meter J C) (τ : Attainable.Row)
    (X : Kind) (x : Vec d) (a : ℕ → ℕ) (e : ℕ → Deal d) : Prop where
  ok : ∀ k, live e k → allowed τ (e k)
  cost : ∀ k, live e k → ∀ t, Pay M P (e k) t
  effective : X = .C ∨ X = .D → Computable a
  stops : X = .S → done (e 0) = true
  rates : ∀ {f : Tape d} (S : Scene f), S.E = live e → (∀ k, S.band k = (e k).1) →
    (X = .D → Computable S.first) → Achieves X f x

def Presents (M : Meter I A) (P : Meter J C) (R : Menu d)
    (τ : Attainable.Row) (X : Kind) (x : Vec d) :=
  ∃ j a e, (∀ k, live e k → R.accept (note j a k)) ∧
    (∀ k, R.item (note j a k) = e k) ∧ Show M P τ X x a e

structure Infinite (R : Menu d) (τ : Attainable.Row) (X : Kind) (x : Vec d)
    (j : ℕ) (a : ℕ → ℕ) (B : Amount) {f : Tape d} (S : Scene f) : Prop where
  installed : ∀ k, S.E k
  band : ∀ k, S.band k = (R.item (note j a k)).1
  accept : ∀ k, R.accept (note j a k)
  ok : ∀ k, allowed τ (R.item (note j a k))
  next : ∀ k, done (R.item (note j a k)) = false
  rates : Cap f x B
  dominated : X = .C ∨ X = .D → Dominated a
  modulus : X = .D → Computable B
  unending : X ≠ .S

structure Sound (M : Meter I A) (P : Meter J C) (R : Menu d) (τ : Attainable.Row)
    (h β : ℚ) (s : Bool) (D : RangeData d) : Prop where
  rules : Rules M P R τ β (extend β D.K)
  terminal : ∀ X, Included s X → ∀ x ∈ box d h, ∀ w, R.accept w →
    allowed τ (R.item w) → done (R.item w) = true → (∀ t, Pay M P (R.item w) t) →
    point (R.item w).1.1 ≤ x → x ∈ D.U X
  stream : ∀ X, Included s X → ∀ x ∈ box d h, x ∉ interior (extend β D.K) →
    ∀ j a B {f : Tape d} (S : Scene f), Infinite R τ X x j a B S → x ∈ D.U X

structure Ready (M : Meter I A) (P : Meter J C) (R : Menu d) (τ : Attainable.Row)
    (h β : ℚ) (s : Bool) (D : RangeData d) : Prop extends Sound M P R τ h β s D where
  open_set : ∀ X, ∀ x ∈ subpeak d β ∩ interior D.K, Presents M P R τ X x
  complete : ∀ X, Included s X → ∀ x ∈ D.U X, Presents M P R τ X x

end Offerings

end Attainable
end
