module

public import RateReview.Proofs.Signal.Switch

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter
namespace Attainable

namespace Signal
open Design Effective Geometry


variable {g : Net} {U K : Type}

abbrev Letter (K : Type) := K → Bool
abbrev Inputs (g : Net) (K : Type) := ℕ → Site g → Letter K
abbrev Moves (g : Net) (U : Type) := ℕ → Site g → U

/-- A synchronous family of finite observers. The occurrence of a forbidden
event is a conjunction over vertices. A finite depth uses only the stated
number of past letters. Without a depth bound the observers are recurrent. -/
structure Monitor (g : Net) (U K : Type) where
  Q : Type
  J : Type
  [states : Fintype Q]
  [events : Fintype J]
  init : Site g → Q
  restart : Site g → U → Bool
  step : Site g → U → Q → Letter K → Q
  bad : J → Site g → U → Q → Letter K → Prop
  depth : Option ℕ

attribute [instance] Monitor.states Monitor.events

namespace Monitor

variable (D : Monitor g U K)
abbrev Layer := Fin (D.depth.getD 0 + 1)

def top : D.Layer := Fin.last _
def pred (l : D.Layer) : Option D.Layer :=
  if D.depth = none then some l else
    if h : 0 < l.val then some ⟨l.val-1,by omega⟩ else none

def source (v : Site g) (a : U) (l : D.Layer) :=
  if D.restart v a then none else D.pred l

abbrev History := Site g → D.Layer → D.Q

def prior (q : D.History) (v : Site g) (a : U) (l : D.Layer) : D.Q :=
  ((D.source v a l).map (q v)).getD (D.init v)

def trace (r : Inputs g K) (u : Moves g U) : ℕ → D.History
  | 0 => fun v _ => D.init v
  | t+1 => fun v l =>
    D.step v (u t v) (D.prior (trace r u t) v (u t v) l) (r t v)

def OK (r : Inputs g K) (u : Moves g U) (t : ℕ) : Prop :=
  ∀ j, ∃ v, ¬ D.bad j v (u t v) (D.prior (D.trace r u t) v (u t v) D.top) (r t v)

def LegalMoves (r : Inputs g K) (u : Moves g U) :=
  (∀ v, D.restart v (u 0 v) = true) ∧ ∀ t, D.OK r u t

theorem prior_reset {v a} (hr : D.restart v a = true) (q : D.History) (l : D.Layer) :
    D.prior q v a l = D.init v := by simp [prior,source,hr]

theorem prior_zero (r : Inputs g K) (u : Moves g U) (v a l) :
    D.prior (D.trace r u 0) v a l = D.init v := by
  unfold prior
  cases D.source v a l <;> rfl

theorem prior_loop (hd : D.depth = none) {v a} (hr : D.restart v a = false)
    (q : D.History) (l : D.Layer) : D.prior q v a l = q v l := by
  simp [prior,source,pred,hd,hr]

end Monitor

/-- The comparison block has no effect on any sensor. Its only inputs from
the execution are the local action and private fresh disturbances. -/
structure Bank (U : Type) where
  E : Type
  Y : Type
  [selectors : Fintype E]
  [registers : Fintype Y]
  transform : Option Y → U → ℕ → (E → ℝ) → (Option Y → ℝ) → ℝ
  poly : ∀ (X : Type) k (args : X → List ℝ) (e : X → E → ℝ) (y : X → Option Y → ℝ),
    (∀ i, Expr k args (fun _ x => e x i)) → (∀ i, Expr k args (fun _ x => y x i)) →
    ∀ i a, Expr k args (fun n x => transform i a n (e x) (y x))

attribute [instance] Bank.selectors Bank.registers

namespace Bank

variable (B : Bank U)

def trajectory (n : ℕ) (u : ℕ → U) (e : ℕ → B.E → ℝ) (y : ℕ → Option B.Y → ℝ)
    (r : ℝ) (t : ℕ) :=
  ∀ k < t, Cube r (fun i => B.transform i (u k) n (e k) (y k)) (y (k+1))

def Upper (n : ℕ) (u : ℕ → U) (R δ s : ℝ) :=
  ∀ (t : ℕ) (e : ℕ → B.E → ℝ) (y : ℕ → Option B.Y → ℝ),
    (∀ k ≤ t, ∀ i, |e k i| ≤ if k = 0 then R else 1+δ) →
    B.trajectory n u e y (1+δ) t →
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      (∀ i, |B.transform (some i) (u t) n (e t) (y t)| ≤ 1+5*a) ∧
      |B.transform none (u t) n (e t) (y t)| ≤ 6-a-s-δ

/-- Necessity at each instant. The last disturbance is outside the trajectory
prefix, so it may be chosen at a new extremal value. -/
def Lower (n : ℕ) (u : ℕ → U) (r : ℝ) (t : ℕ) :=
  ∀ (e : ℕ → B.E → ℝ) (y : ℕ → Option B.Y → ℝ),
    (∀ k i, |e k i| ≤ 1) → y 0 = 0 → B.trajectory n u e y r t →
    (∀ i, B.transform (some i) (u t) n (e t) (y t) = -1) →
    B.transform none (u t) n (e t) (y t) + r ≤ 7

end Bank

end Signal

end Attainable
end
