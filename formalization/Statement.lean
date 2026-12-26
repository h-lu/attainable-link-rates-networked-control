module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Attainable Link Rates for Robust Invariance in Networked Control

Definitions for the statement review of Haibo Lu's Theorems A–G, edition 0140ec8d.
No paper theorem is proved or assumed. Each review packet has its own goal module.
The Pi2 convention follows Haibo Lu, Bridge/Hierarchy.lean (Apache-2.0). See NOTICE.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Set
namespace Attainable

/-! ## Rational data and the directed network -/

/-- A signed numerator and a denominator minus one. All codes have positive denominator. -/
abbrev Fraction := ℤ × ℕ

/-- The rational number denoted by a fraction code. -/
def rat (a : Fraction) : ℚ := (a.1 : ℚ) / ((a.2 : ℚ) + 1)

/-- Vectors with componentwise order, ambient topology and maximum norm. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A polynomial is a sum of monomials. Repeated indices encode powers. -/
abbrev Poly := List (Fraction × List ℕ)

/-- A disjunction of conjunctions. Tags 0 and 1 mean nonnegative and positive. -/
abbrev Formula := List (List (ℕ × Poly))

/-- All monomials refer only to the indicated variables. -/
def Uses (k : ℕ) (f : Poly) : Prop := ∀ term ∈ f, ∀ j ∈ term.2, j < k

/-- Interpret a sparse polynomial. A constant uses the empty product. -/
def polyValue (f : Poly) (x : List ℝ) : ℝ :=
  (f.map fun t => (rat t.1 : ℝ) * (t.2.map fun j => x.getD j 0).prod).sum

/-- Only the specified signs and variables occur in the semialgebraic code. -/
def SyntaxOK (k : ℕ) (s : Formula) : Prop :=
  ∀ clause ∈ s, ∀ atom ∈ clause, atom.1 ≤ 1 ∧ Uses k atom.2

/-- Semantics of a finite rational semialgebraic description. -/
def Holds (s : Formula) (x : List ℝ) : Prop :=
  ∃ clause ∈ s, ∀ atom ∈ clause,
    if atom.1 = 0 then 0 ≤ polyValue atom.2 x else 0 < polyValue atom.2 x

/-- A finite directed graph with vertices numbered from zero and ordered edge positions. -/
structure Net where
  count : ℕ
  links : List (ℕ × ℕ)

/-- Endpoints exist. Parallel edges and loops have not been excluded. -/
def GraphOK (g : Net) : Prop := ∀ a ∈ g.links, a.1 < g.count ∧ a.2 < g.count

/-- Actions, one polynomial per state coordinate, and one formula per sensor reading. -/
abbrev LocalData := List (List Fraction) × List Poly × List Formula

/-- All plant data are finite. The target and required positive depth are included. -/
structure Plant where
  nodes : List LocalData
  links : List (ℕ × ℕ)
  peaks : List ℕ
  goal : Formula
  depth : Fraction

/-- Graph of a plant without its peak or dynamical data. -/
def network (p : Plant) : Net := ⟨p.nodes.length, p.links⟩

/-- Vertex positions. -/
abbrev Vertex (p : Plant) := Fin p.nodes.length

/-- Edge positions, including paid loops. -/
abbrev Edge (p : Plant) := Fin p.links.length

/-- Local action vectors. Commands select positions in this list. -/
def actions (p : Plant) (v : Vertex p) := (p.nodes.get v).1

/-- One update polynomial per coordinate at this vertex. -/
def rows (p : Plant) (v : Vertex p) := (p.nodes.get v).2.1

/-- All observation fibers, indexed by the finite reading alphabet. -/
def fibers (p : Plant) (v : Vertex p) := (p.nodes.get v).2.2

/-- Local state dimension. -/
abbrev dim (p : Plant) (v : Vertex p) := (rows p v).length

/-- Joint state, with independent coordinates in each vertex block. -/
abbrev State (p : Plant) := (v : Vertex p) → Vec (dim p v)

/-- The variable order of the joint target is vertex first, coordinate second. -/
def flatten (p : Plant) (x : State p) : List ℝ :=
  (List.ofFn fun v => List.ofFn (x v)).flatten

/-- Joint target, with no product assumption. -/
def target (p : Plant) : Set (State p) := {x | Holds p.goal (flatten p x)}

/-- A possible letter at a local state. Several letters may be possible. -/
def Reading (p : Plant) (v : Vertex p) (x : Vec (dim p v)) (y : ℕ) : Prop :=
  y < (fibers p v).length ∧ Holds ((fibers p v).getD y []) (List.ofFn x)

/-- Nonempty equal-arity rational actions, polynomial arity and total finite sensing. -/
def LocalOK (p : Plant) (v : Vertex p) : Prop :=
  let m := ((actions p v).getD 0 []).length
  actions p v ≠ [] ∧ ((actions p v).map fun u => u.map rat).Nodup ∧
  (∀ u ∈ actions p v, u.length = m) ∧ (∀ f ∈ rows p v, Uses (dim p v + m) f) ∧
  fibers p v ≠ [] ∧ (∀ s ∈ fibers p v, SyntaxOK (dim p v) s) ∧
  ∀ x, ∃ y, Reading p v x y

/-- Valid instances of §2. All indices, observations, peaks, depth and target are checked. -/
def Valid (p : Plant) : Prop :=
  GraphOK (network p) ∧ p.peaks.length = p.links.length ∧ (∀ k ∈ p.peaks, 2 ≤ k) ∧
  (∀ v, LocalOK p v) ∧ 0 < rat p.depth ∧
  SyntaxOK (flatten p 0).length p.goal ∧ (target p).Nonempty ∧ IsCompact (target p)

/-- Peak of an edge. Validity rules out missing entries. -/
def peak (p : Plant) (e : Edge p) := p.peaks.getD e.val 0

/-- A common integer peak. In particular, binary links have common peak two. -/
def CommonPeak (p : Plant) (k : ℕ) : Prop := 2 ≤ k ∧ ∀ e, peak p e = k

/-- The local polynomial maps use only the local state followed by the selected action. -/
def update (p : Plant) (x : State p) (u : Vertex p → ℕ) : State p :=
  fun v j => polyValue ((rows p v).get j)
    (List.ofFn (x v) ++ (((actions p v).getD (u v) []).map fun a => (rat a : ℝ)))

/-! ## Tick order and robust safety -/

/-- A calendar is fixed independently of all trials. -/
abbrev Calendar (p : Plant) := Edge p → ℕ → ℕ

/-- The controller receives one vector per tick, with all nonincoming coordinates zeroed. -/
abbrev Mail (p : Plant) := Edge p → ℕ

/-- Separate deterministic devices. Histories contain the current reading or current mail. -/
structure Protocol (p : Plant) where
  clock : Calendar p
  send : Edge p → List ℕ → ℕ
  act : Vertex p → List (Mail p) → ℕ

/-- All nonempty formal histories have legal outputs. Unused entries may be padded. -/
def Legal (p : Plant) (s : Protocol p) : Prop :=
  (∀ e t, 1 ≤ s.clock e t ∧ s.clock e t ≤ peak p e) ∧
  (∀ e (h : List ℕ), h ≠ [] → 1 ≤ s.send e h ∧ s.send e h ≤ s.clock e (h.length - 1)) ∧
  ∀ v (h : List (Mail p)), h ≠ [] → s.act v h < (actions p v).length

/-- First n terms in temporal order. -/
def initial {α : Type} (f : ℕ → α) (n : ℕ) : List α := (List.range n).map f

/-- Simultaneous sends. Incoming traffic is never an argument to a sensor. -/
def letters (p : Plant) (s : Protocol p) (y : ℕ → Vertex p → ℕ) (t : ℕ) : Mail p :=
  fun e => s.send e (initial (fun a => (List.ofFn (y a)).getD (p.links.get e).1 0) (t+1))

/-- Control follows receipt, retaining exactly the history on the incoming edges. -/
def commands (p : Plant) (s : Protocol p) (y : ℕ → Vertex p → ℕ)
    (t : ℕ) : Vertex p → ℕ :=
  fun v => s.act v (initial (fun a e =>
    if (p.links.get e).2 = v.val then letters p s y a e else 0) (t+1))

/-- The original, unweighted closed coordinate cube. -/
def InCube (p : Plant) (r : ℝ) (x z : State p) : Prop :=
  ∀ v j, |z v j - x v j| ≤ r

/-- Depth η means containment of the entire translated closed cube. -/
def AtDepth (p : Plant) (x : State p) : Prop :=
  ∀ z, InCube p (rat p.depth) x z → z ∈ target p

/-- Safety for n ticks, including all trials from the full joint target.
The residual in the update may be chosen independently in every coordinate at every tick. -/
def SafeThrough (p : Plant) (s : Protocol p) (r : ℝ) (n : ℕ) : Prop :=
  ∀ (x : ℕ → State p) (y : ℕ → Vertex p → ℕ), x 0 ∈ target p →
    (∀ t < n, (∀ v, Reading p v (x t v) (y t v)) ∧
      InCube p r (update p (x t) (commands p s y t)) (x (t+1))) →
    ∀ t < n, AtDepth p (x (t+1))

/-- One protocol is safe for all horizons at one radius. -/
def SafeAt (p : Plant) (s : Protocol p) (r : ℝ) : Prop :=
  Legal p s ∧ ∀ n, SafeThrough p s r n

/-- The two disturbance specifications, denoted 0 and + in the paper. -/
inductive Row where
  | base
  | reserve

/-- Prescribed radius one, or a strictly larger disturbance cube. -/
def Radius (τ : Row) (r : ℝ) : Prop :=
  match τ with
  | .base => r = 1
  | .reserve => 1 < r

/-- The radius may depend on the chosen protocol but not on the trial or horizon. -/
def Safe (p : Plant) (τ : Row) (s : Protocol p) : Prop :=
  ∃ r : ℝ, Radius τ r ∧ SafeAt p s r

/-! ## Worst windows and the four protocol classes -/

/-- A full real allocation. Nonnegativity is imposed by the feasibility predicate. -/
abbrev Budget (p : Plant) := Edge p → ℝ

/-- Total cost on [a,a+n). -/
def blockCost (c : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, c (a+t)

/-- Average on a nonempty window. Calls in the statements always have positive length. -/
def average (c : ℕ → ℝ) (a n : ℕ) : ℝ := blockCost c a n / (n : ℝ)

/-- The second formula of (2.3), with a separate supremum over starts at each length. -/
def longRate (c : ℕ → ℝ) : ℝ := ⨅ n : ℕ, ⨆ a : ℕ, average c a (n+1)

/-- Cost of using an alphabet of the prescribed size. -/
def cost {p : Plant} (s : Protocol p) (e : Edge p) (t : ℕ) : ℝ :=
  Real.logb 2 (s.clock e t : ℝ)

/-- The rate inequalities are separate for every edge. -/
def Meets {p : Plant} (s : Protocol p) (R : Budget p) : Prop :=
  0 ≤ R ∧ ∀ e, longRate (cost s e) ≤ R e

/-- Precision 2⁻ᵏ. -/
def tolerance (k : ℕ) : ℝ := 1 / (2 : ℝ)^k

/-- One common bound for every edge, start, and sufficiently long length, as in (2.4).
The arbitrary value at zero plays no role. Computability is a separate requirement. -/
def WindowBound {p : Plant} (s : Protocol p) (R : Budget p) (N : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 1 ≤ N k ∧
    ∀ (e : Edge p) (a n : ℕ), N k ≤ n → average (cost s e) a n ≤ R e + tolerance k

/-- All maps are total algorithms, including on unreachable inputs. No budget oracle. -/
def Algorithmic {p : Plant} (s : Protocol p) : Prop :=
  (∀ e, Computable (s.clock e)) ∧ (∀ e, Computable (s.send e)) ∧ ∀ v, Computable (s.act v)

/-- A fixed initial state and a finite transition table on the image of the input normalization.
The output state can remember the last letter. There is no time argument. -/
def Device {α : Type} (normalize : α → α) (f : List α → ℕ) : Prop :=
  ∃ (n : ℕ) (q : Fin n) (step : Fin n → α → Fin n) (out : Fin n → ℕ),
    ∀ h, f h = out ((h.map normalize).foldl step q)

/-- An autonomous clock with a fixed initial state. -/
def ClockMachine (f : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (q : Fin n) (step : Fin n → Fin n) (out : Fin n → ℕ),
    ∀ t, f t = out (Nat.rec q (fun _ state => step state) t)

/-- The separate outgoing devices may be combined by a finite product.
Both normalizations are identities on their legal alphabets, including padding. -/
def FiniteState {p : Plant} (s : Protocol p) : Prop :=
  (∀ e, ClockMachine (s.clock e)) ∧
  (∀ e, Device (fun a => a % ((p.nodes.getD (p.links.get e).1 ([], [], [])).2.2.length))
    (s.send e)) ∧
  ∀ v, Device (fun mail e => mail e % (peak p e + 1)) (s.act v)

/-- Arbitrary, computable, computable with modulus, and finite state. -/
inductive Kind where
  | A
  | C
  | D
  | S

/-- Information and computability restrictions of Definition 2.2.
All functions on the countable discrete histories in A are allowed. -/
def OfKind {p : Plant} (X : Kind) (s : Protocol p) (R : Budget p) : Prop :=
  match X with
  | .A => True
  | .C => Algorithmic s
  | .D => Algorithmic s ∧ ∃ N : ℕ → ℕ, Computable N ∧ WindowBound s R N
  | .S => FiniteState s

/-- One safe protocol meets the complete allocation under the specified restrictions. -/
def Attains (p : Plant) (τ : Row) (X : Kind) (s : Protocol p) (R : Budget p) : Prop :=
  Safe p τ s ∧ Meets s R ∧ OfKind X s R

/-- Full, unclipped feasibility region. -/
def region (p : Plant) (τ : Row) (X : Kind) : Set (Budget p) :=
  {R | ∃ s : Protocol p, Attains p τ X s R}

/-! ## Finite codes and effective pointclasses -/

/-- Nested lists and pairs in the exact field order of Plant. -/
abbrev RawPlant := List LocalData × List (ℕ × ℕ) × List ℕ × Formula × Fraction

/-- Decode a plant without silently repairing invalid dimensions or indices. -/
def readPlant (n : ℕ) : Plant :=
  let u := Denumerable.ofNat RawPlant n
  ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2⟩

/-- Rational budgets are given as a list in edge order. -/
def prices (p : Plant) (b : List Fraction) : Budget p :=
  fun e => (rat (b.getD e.val (0,0)) : ℝ)

/-- The input code pairs a plant code with a list of rational prices. -/
def plantPart (n : ℕ) := readPlant n.unpair.1

/-- Budget field of a joint input. -/
def pricePart (n : ℕ) := Denumerable.ofNat (List Fraction) n.unpair.2

/-- Full rate vector of a joint input. -/
def inputRate (n : ℕ) := prices (plantPart n) (pricePart n)

/-- Input domain. Extra and missing rational entries are rejected. -/
def Input (n : ℕ) : Prop :=
  Valid (plantPart n) ∧ (pricePart n).length = (plantPart n).links.length ∧ 0 ≤ inputRate n

/-- A pointclass of decision problems on natural numbers. -/
abbrev Level := (ℕ → Prop) → Prop

/-- Σ⁰₁, one existential block over a decidable relation. -/
def Sigma1 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ → Prop, ComputablePred T ∧ ∀ n, P n ↔ ∃ a, T (n,a)

/-- Π⁰₁, one universal block over a decidable relation. -/
def Pi1 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ → Prop, ComputablePred T ∧ ∀ n, P n ↔ ∀ a, T (n,a)

/-- Π⁰₂ with a total decidable matrix, as in GC.Arithmetic.Pi2. -/
def Pi2 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ × ℕ → Prop, ComputablePred T ∧ ∀ n, P n ↔ ∀ a, ∃ b, T (n,a,b)

/-- Σ⁰₂ with a total decidable matrix. -/
def Sigma2 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ × ℕ → Prop, ComputablePred T ∧ ∀ n, P n ↔ ∃ a, ∀ b, T (n,a,b)

/-- Σ⁰₃ with a total decidable matrix. -/
def Sigma3 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ × ℕ × ℕ → Prop, ComputablePred T ∧
    ∀ n, P n ↔ ∃ a, ∀ b, ∃ c, T (n,a,b,c)

/-- Σ⁰₄ with a total decidable matrix. -/
def Sigma4 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ × ℕ × ℕ × ℕ → Prop, ComputablePred T ∧
    ∀ n, P n ↔ ∃ a, ∀ b, ∃ c, ∀ d, T (n,a,b,c,d)

/-- Lightface Σ¹₁, existence of a path passing one computable test at every length. -/
def Sigma11 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × List ℕ → Prop, ComputablePred T ∧
    ∀ n, P n ↔ ∃ f : ℕ → ℕ, ∀ k, T (n, initial f k)

/-- Completeness on admissible inputs. The upper bound rejects malformed inputs.
Every reduction is total and lands in the specified subfamily even on negative instances. -/
def CompleteWith (L : Level) (valid yes landing : ℕ → Prop) : Prop :=
  L (fun n => valid n ∧ yes n) ∧
  ∀ P, L P → ∃ f : ℕ → ℕ, Computable f ∧
    ∀ n, valid (f n) ∧ landing (f n) ∧ (P n ↔ yes (f n))

/-- Completeness without a further restriction on the image of the reductions. -/
def CompleteOn (L : Level) (valid yes : ℕ → Prop) : Prop :=
  CompleteWith L valid yes (fun _ => True)

/-- Qualitative membership question with plant and rational budget as joint input. -/
def FeasibleInput (τ : Row) (X : Kind) (n : ℕ) : Prop :=
  inputRate n ∈ region (plantPart n) τ X

/-- The two rows of Theorem A, in order A, C, D, S. -/
def ordinaryLevel (τ : Row) (X : Kind) : Level :=
  match X, τ with
  | .A, _ => Sigma11
  | .C, _ => Sigma4
  | .D, _ => Sigma3
  | .S, .base => Sigma2
  | .S, .reserve => Sigma1

/-! ## Joint targets, sensing and memory -/

/-- Rational coordinates in the same order as a joint state. -/
abbrev RationalState (p : Plant) := (v : Vertex p) → Fin (dim p v) → ℚ

/-- Include a rational state in the joint space. -/
def realState {p : Plant} (x : RationalState p) : State p := fun v j => (x v j : ℝ)

/-- Finite union of closed rational coordinate boxes in the joint space. -/
def Boxes (p : Plant) : Prop :=
  ∃ L : List (RationalState p × RationalState p),
    target p = {x | ∃ b ∈ L, realState b.1 ≤ x ∧ x ≤ realState b.2}

/-- One compact rational polytope of nonempty ambient interior. -/
def Polytope (p : Plant) : Prop :=
  IsCompact (target p) ∧ (interior (target p)).Nonempty ∧
  ∃ L : List (RationalState p),
    target p = convexHull ℝ {x | ∃ q ∈ L, x = realState q}

/-- A rational matrix on all coordinates, including pairs belonging to different vertices. -/
abbrev JointMatrix (p : Plant) := (v : Vertex p) → Fin (dim p v) → RationalState p

/-- A joint quadratic form with all mixed terms. -/
def quadratic (p : Plant) (A : JointMatrix p) (x : State p) : ℝ :=
  ∑ v, ∑ i, ∑ u, ∑ j, x v i * (A v i u j : ℝ) * x u j

/-- One full-dimensional rational ellipsoid. The dimension is a field of the input data. -/
def Ellipsoid (p : Plant) : Prop :=
  (interior (target p)).Nonempty ∧
  ∃ (c : RationalState p) (A : JointMatrix p),
    (∀ v i u j, A v i u j = A u j v i) ∧
    (∀ x : State p, x ≠ 0 → 0 < quadratic p A x) ∧
    target p = {x | quadratic p A (x - realState c) ≤ 1}

/-- Bounded additive measurement error followed by a total deterministic rational quantizer.
Every error within the bound is possible, including boundary values. -/
def Measured (p : Plant) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∀ v : Vertex p, ∃ q : List Formula,
    q.length = (fibers p v).length ∧ (∀ s ∈ q, SyntaxOK (dim p v) s) ∧
    (∀ z : Vec (dim p v), ∃! y : ℕ, y < q.length ∧ Holds (q.getD y []) (List.ofFn z)) ∧
    ∀ x y, Reading p v x y ↔ y < q.length ∧
      ∃ z : Vec (dim p v), ‖z - x‖ ≤ (δ : ℝ) ∧ Holds (q.getD y []) (List.ofFn z)

/-- A joint action with one legal choice per vertex. -/
def ActionOK (p : Plant) (a : Vertex p → ℕ) : Prop :=
  ∀ v, a v < (actions p v).length

/-- Diagonally weighted maximum norm. The ordinary norm on each finite Pi space is a maximum. -/
def weighted (p : Plant) (w x : State p) : ℝ :=
  ‖(fun v j => w v j * x v j : State p)‖

/-- A single enclosing product box, one weight vector and one strict contraction factor.
Equal additive disturbances cancel from this difference. Safety uses the unweighted cube. -/
def Contracts (p : Plant) : Prop :=
  ∃ (l h w : State p) (c : ℝ), target p ⊆ Icc l h ∧
    (∀ v j, 0 < w v j) ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ a, ActionOK p a → ∀ x ∈ Icc l h, ∀ y ∈ Icc l h,
      weighted p w (update p x a - update p y a) ≤ c * weighted p w (x - y)

/-- State after t steps for externally fixed sequences of actions and disturbances. -/
def afterSteps (p : Plant) (a : ℕ → Vertex p → ℕ) (w : ℕ → State p)
    (x : State p) (t : ℕ) : State p :=
  Nat.rec (motive := fun _ => State p) x (fun i z => update p z (a i) + w i) t

/-- A uniform finite forgetting time for the plant, with no restriction on protocol memory. -/
def Forgets (p : Plant) : Prop :=
  ∃ m : ℕ, ∀ (a : ℕ → Vertex p → ℕ) (w : ℕ → State p),
    (∀ t, ActionOK p (a t)) → ∀ (x y : State p) (t : ℕ), m ≤ t →
      afterSteps p a w x t = afterSteps p a w y t

/-! ## Distinguished coordinates, finite tables and the ambient envelope -/

/-- Edge positions in the order in which the d budgets are varied. -/
abbrev Pricing (d : ℕ) := Fin d → ℕ

/-- The priced edges exist and are pairwise distinct. -/
def Distinguished {d : ℕ} (p : Plant) (j : Pricing d) : Prop :=
  Function.Injective j ∧ ∀ i, j i < p.links.length

/-- Fill the unpriced edges with one bit. A priced edge has a unique preimage. -/
def fill {d : ℕ} (p : Plant) (j : Pricing d) (x : Vec d) : Budget p :=
  fun e => if h : ∃ i, j i = e.val then x (Classical.choose h) else 1

/-- Read the selected coordinates of a full rate vector. -/
def extractRates {d : ℕ} (p : Plant) (j : Pricing d) (r : Budget p) : Vec d :=
  fun i => (List.ofFn r).getD (j i) 0

/-- Feasible prices with all other links at their binary peaks. No clipping to a box yet. -/
def pricedRegion {d : ℕ} (p : Plant) (j : Pricing d) (τ : Row) (X : Kind) : Set (Vec d) :=
  {x | fill p j x ∈ region p τ X}

/-- Upper closure in the full ambient order. It sends the empty set to the empty set. -/
def upward {α : Type} [Preorder α] (s : Set α) : Set α := {x | ∃ y ∈ s, y ≤ x}

/-- First take convex combinations, then add the nonnegative orthant, then close. -/
def envelope {d : ℕ} (s : Set (Vec d)) : Set (Vec d) := closure (upward (convexHull ℝ s))

/-- W in Corollary 2.5. Only the nonempty finite prefix must be safe.
All finite formal tables have unrestricted legal extensions for the unused ticks. -/
def means (p : Plant) (τ : Row) : Set (Budget p) :=
  {x | ∃ (s : Protocol p) (r : ℚ) (n : ℕ), Legal p s ∧ Radius τ r ∧ 0 < n ∧
    SafeThrough p s r n ∧ x = fun e => average (cost s e) 0 n}

/-- Every coordinate of the left vector is strictly smaller, including at equality faces. -/
def StrictlyBelow {ι : Type} (x y : ι → ℝ) : Prop := ∀ i, x i < y i

/-- W determines the ambient closure. Strict attainment uses one protocol and all edges. -/
def CommonClosure : Prop :=
  ∀ p : Plant, Valid p → ∀ τ X, closure (region p τ X) = envelope (means p τ) ∧
  ∀ R : Budget p, 0 ≤ R →
    ((∃ s, Attains p τ X s R ∧ ∀ e, longRate (cost s e) < R e) ↔
     ∃ x ∈ means p τ, StrictlyBelow x R)

/-- Rational d-tuples as effective data, with all coordinates supplied. -/
abbrev RatVec (d : ℕ) := Fin d → Fraction

/-- Embed an effective rational vector into real space. -/
def point {d : ℕ} (b : RatVec d) : Vec d := fun i => (rat (b i) : ℝ)

/-- The open coordinate box (0,β)^d. -/
def PositiveBelow {d : ℕ} (β : ℚ) (x : Vec d) : Prop := ∀ i, 0 < x i ∧ x i < β

/-- Half-open box [0,β)^d, with the top face excluded in every coordinate. -/
def subpeak (d : ℕ) (β : ℚ) : Set (Vec d) := {x | ∀ i, 0 ≤ x i ∧ x i < β}

/-- The open rational upper bounds B of (3.1) and their full closed convex upper hull K. -/
def tableEnvelope {d : ℕ} (p : Plant) (j : Pricing d) (τ : Row) (β : ℚ) : Set (Vec d) :=
  envelope {x | ∃ b : RatVec d, x = point b ∧ PositiveBelow β x ∧
    ∃ a ∈ means p τ, StrictlyBelow (extractRates p j a) x}

/-- The clipping box I = [0,h]^d. -/
def box (d : ℕ) (h : ℚ) : Set (Vec d) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ h}

/-- The strict rational room above the box required by §§3–10. -/
def Room (d : ℕ) (h β : ℚ) : Prop := 0 < d ∧ 0 < h ∧ h < β ∧ β < 1

/-- Binary plant with d designated edges. -/
def BinaryDesign {d : ℕ} (p : Plant) (j : Pricing d) : Prop :=
  Valid p ∧ CommonPeak p 2 ∧ Distinguished p j

/-- Agreement on the subpeak box after taking the full closure, for every class. -/
def EnvelopeAgreement : Prop :=
  ∀ (d : ℕ) (h β : ℚ), Room d h β → ∀ (p : Plant) (j : Pricing d), BinaryDesign p j →
    ∀ τ X, subpeak d β ∩ closure (pricedRegion p j τ X) =
      subpeak d β ∩ tableEnvelope p j τ β

/-! ## Effective boundary data in Definition 3.1 -/

/-- A full envelope and one clipped region per class. No conditions are built into the type. -/
structure RangeData (d : ℕ) where
  K : Set (Vec d)
  U : Kind → Set (Vec d)

/-- K is generated by a c.e. set of rational vectors in the strictly positive open box. -/
def Generated {d : ℕ} (β : ℚ) (K : Set (Vec d)) : Prop :=
  ∃ B : RatVec d → Prop, REPred B ∧ (∀ b, B b → PositiveBelow β (point b)) ∧
    K = envelope {x | ∃ b, B b ∧ x = point b}

/-- x is dyadic in every coordinate. -/
def Dyadic {d : ℕ} (x : Vec d) : Prop :=
  ∀ i, ∃ (m : ℤ) (k : ℕ), x i = (m : ℝ) * tolerance k

/-- A stream of digit columns names x, with either expansion allowed at a dyadic. -/
def BinaryName {d : ℕ} (a : ℕ → Fin d → Bool) (x : Vec d) : Prop :=
  ∀ i, x i = ∑' n : ℕ, if a n i then tolerance (n+1) else 0

/-- One decidable synchronized tree test on digit columns and an arbitrary Baire witness.
Testing all lengths includes every shorter prefix. -/
def EffectiveAnalytic {d : ℕ} (h : ℚ) (U : Set (Vec d)) : Prop :=
  ∃ T : List (Fin d → Bool) × List ℕ → Prop, ComputablePred T ∧
    ∀ x, x ∈ U ↔ x ∈ box d h ∧
      ∃ (a : ℕ → Fin d → Bool) (f : ℕ → ℕ), BinaryName a x ∧
        ∀ n, T (initial a n, initial f n)

/-- Upper relative to I, with membership of both points taken in that box. -/
def RelativeUpper {d : ℕ} (h : ℚ) (U : Set (Vec d)) : Prop :=
  U ⊆ box d h ∧ ∀ x ∈ U, ∀ y ∈ box d h, x ≤ y → y ∈ U

/-- (3.3). Values are total dyadics even at ineligible j. The last two indices start at 1. -/
def CDescription {d : ℕ} (h β : ℚ) (U : Set (Vec d)) : Prop :=
  ∃ (G : ℕ → Prop) (b : ℕ × ℕ × ℕ → RatVec d), Pi2 G ∧ Computable b ∧
    (∀ t, Dyadic (point (b t)) ∧ point (b t) ∈ box d β) ∧
    U = {x | x ∈ box d h ∧ ∃ j, G j ∧ ∀ i,
      (⨅ r : ℕ, ⨆ s : ℕ, point (b (j,r+1,s+1)) i) ≤ x i}

/-- (3.4). A single coordinatewise supremum with a separate Π⁰₂ eligibility test. -/
def DDescription {d : ℕ} (h β : ℚ) (U : Set (Vec d)) : Prop :=
  ∃ (G : ℕ → Prop) (a : ℕ × ℕ → RatVec d), Pi2 G ∧ Computable a ∧
    (∀ t, Dyadic (point (a t)) ∧ point (a t) ∈ box d β) ∧
    U = {x | x ∈ box d h ∧ ∃ j, G j ∧ ∀ i,
      (⨆ s : ℕ, point (a (j,s+1)) i) ≤ x i}

/-- Item (4) in the reserve row. The enumerated rational bases must be in I. -/
def ReserveList {d : ℕ} (h : ℚ) (U : Set (Vec d)) : Prop :=
  ∃ L : RatVec d → Prop, REPred L ∧ (∀ q, L q → point q ∈ box d h) ∧
    U = {x | x ∈ box d h ∧ ∃ q, L q ∧ point q ≤ x}

/-- Run the indexed partial recursive program on a fixed dummy input. -/
def NeverHalts (m : ℕ) : Prop :=
  ¬ ((Denumerable.ofNat Nat.Partrec.Code m).eval 0).Dom

/-- (3.5). When internal is true, the membership test in K applies to every listed
pair, including all pairs whose program eventually halts. -/
def NominalList {d : ℕ} (h : ℚ) (D : RangeData d) (internal : Bool) : Prop :=
  ∃ L : RatVec d × ℕ → Prop, REPred L ∧
    (∀ t, L t → point t.1 ∈ box d h ∧ (internal = true → point t.1 ∈ D.K)) ∧
    D.U .S = {x | x ∈ box d h ∧ ∃ t, L t ∧ NeverHalts t.2 ∧ point t.1 ≤ x}

/-- Choice between the four-class prescription and the prescription omitting S. -/
def Included (withS : Bool) (X : Kind) : Prop := withS = true ∨ X ≠ .S

/-- Items (1)–(3). If S is omitted, no occurrence of U(S) constrains the tuple. -/
def CoreData {d : ℕ} (h β : ℚ) (withS : Bool) (D : RangeData d) : Prop :=
  IsClosed D.K ∧ IsUpperSet D.K ∧ Generated β D.K ∧
  (if withS then box d h ∩ interior D.K ⊆ D.U .S ∧ D.U .S ⊆ D.U .D
   else box d h ∩ interior D.K ⊆ D.U .D) ∧
  D.U .D ⊆ D.U .C ∧ D.U .C ⊆ D.U .A ∧ D.U .A ⊆ box d h ∩ D.K ∧
  RelativeUpper h (D.U .A) ∧ EffectiveAnalytic h (D.U .A) ∧
  CDescription h β (D.U .C) ∧ DDescription h β (D.U .D)

/-- Necessary conditions in the chosen row. The nominal list need not be internal. -/
def NecessaryData {d : ℕ} (h β : ℚ) (withS : Bool) (τ : Row) (D : RangeData d) : Prop :=
  CoreData h β withS D ∧ (withS = true →
    match τ with
    | .base => NominalList h D false
    | .reserve => ReserveList h (D.U .S))

/-- Both vertical inclusions in (3.6), with precisely the requested protocol classes. -/
def Vertical {d : ℕ} (withS : Bool) (base plus : RangeData d) : Prop :=
  plus.K ⊆ base.K ∧ ∀ X, Included withS X → plus.U X ⊆ base.U X

/-- A finite intersection of closed rational halfspaces. K can be empty or unbounded. -/
def RationalPolyhedral {d : ℕ} (K : Set (Vec d)) : Prop :=
  ∃ f : List (RatVec d × Fraction),
    K = {x | ∀ t ∈ f, (∑ i, point t.1 i * x i) ≤ (rat t.2 : ℝ)}

/-! ## Polynomial time in Proposition 7.1 -/

/-- Binary digits, low order first, with a separate end symbol. Zero has no digits. -/
def binaryWord (n : ℕ) : List (Option Bool) :=
  ((Nat.digits 2 n).map fun b => some (decide (b = 1))) ++ [none]

/-- A sign followed by the absolute numerator and positive denominator in binary. -/
def rationalWord (q : ℚ) : List (Option Bool) :=
  [some (decide (q.num < 0))] ++ binaryWord q.num.natAbs ++ binaryWord q.den

/-- A rational query in I, together with the requested precision. -/
abbrev Query (d : ℕ) (h : ℚ) :=
  {q : (Fin d → ℚ) × ℕ // (fun i => (q.1 i : ℝ)) ∈ box d h}

/-- Fixed dimension, binary rational coordinates and m in unary. The length charges m. -/
def queryWord {d : ℕ} {h : ℚ} (q : Query d h) : List (Option Bool) :=
  (List.ofFn fun i => rationalWord (q.val.1 i)).flatten ++ List.replicate q.val.2 none

/-- Polynomial approximation of the maximum-norm distance on rational arguments.
Require every stack alphabet to be finite, in addition to FinTM2's finite control. -/
def FastDistance {d : ℕ} (h : ℚ) (K : Set (Vec d)) : Prop :=
  K.Nonempty ∧ ∃ f : Query d h → ℚ,
    (∃ M : Turing.TM2ComputableInPolyTime queryWord rationalWord f, ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ q, |(f q : ℝ) - Metric.infDist (fun i => (q.val.1 i : ℝ)) K| ≤ tolerance q.val.2

/-- No internal list is required for the polyhedral case or the alternative of Proposition 7.1.
For three classes there is no S condition at all. -/
def SufficientData {d : ℕ} (h β : ℚ) (withS : Bool) (τ : Row) (D : RangeData d) : Prop :=
  CoreData h β withS D ∧ (withS = true →
    match τ with
    | .base => NominalList h D true ∨
        (NominalList h D false ∧ (RationalPolyhedral D.K ∨ FastDistance h D.K))
    | .reserve => ReserveList h (D.U .S))

/-! ## Range prescriptions and the auxiliary tree -/

/-- The untransformed envelope and all requested clipped regions agree exactly. -/
def Fits {d : ℕ} (h β : ℚ) (withS : Bool) (p : Plant) (j : Pricing d)
    (τ : Row) (D : RangeData d) : Prop :=
  tableEnvelope p j τ β = D.K ∧
  ∀ X, Included withS X → box d h ∩ pricedRegion p j τ X = D.U X

/-- Necessity on arbitrary binary networks, including feedback and correlated initial states. -/
def RangeNecessity : Prop :=
  ∀ (d : ℕ) (h β : ℚ), Room d h β → ∀ (p : Plant) (j : Pricing d), BinaryDesign p j →
    ∀ withS,
      (∀ τ D, Fits h β withS p j τ D → NecessaryData h β withS τ D) ∧
      ∀ base plus, Fits h β withS p j .base base → Fits h β withS p j .reserve plus →
        Vertical withS base plus

/-- Prescribe the reserve tuple alone, the nominal tuple alone, or both on one plant. -/
inductive Request (d : ℕ) where
  | reserveOnly (plus : RangeData d)
  | baseOnly (base : RangeData d)
  | joint (base plus : RangeData d)

/-- The three sufficiency domains, including omission of S and the distance alternative. -/
def Admissible {d : ℕ} (h β : ℚ) (withS : Bool) (q : Request d) : Prop :=
  match q with
  | .reserveOnly D => SufficientData h β withS .reserve D
  | .baseOnly D => SufficientData h β withS .base D
  | .joint D E => SufficientData h β withS .base D ∧
      SufficientData h β withS .reserve E ∧ Vertical withS D E

/-- A reserve-only prescription is also attained at radius one with the same tuple. -/
def Realizes {d : ℕ} (q : Request d) (fits : Row → RangeData d → Prop) : Prop :=
  match q with
  | .reserveOnly D => fits .reserve D ∧ fits .base D
  | .baseOnly D => fits .base D
  | .joint D E => fits .base D ∧ fits .reserve E

/-- The bounded-memory clause is specific to a reserve-only realization. -/
def ReserveMemory {d : ℕ} (q : Request d) (p : Plant) : Prop :=
  ∀ D, q = .reserveOnly D → Forgets p

/-- A valid simple bipartite graph oriented from sources to sinks. -/
def Bipartite (g : Net) : Prop :=
  GraphOK g ∧ g.links.Nodup ∧ ∃ S : Set ℕ, ∀ e ∈ g.links, e.1 ∈ S ∧ e.2 ∉ S

/-- Attach v→L, v→H, v'→L', v'→H using four new vertices v',L,L',H in that order. -/
def attach (g : Net) (v : ℕ) : Net :=
  let n := g.count
  ⟨n+4, g.links ++ [(v,n+1), (v,n+3), (n,n+2), (n,n+3)]⟩

/-- Price the first d edge positions in order. -/
def firstEdges (d : ℕ) : Pricing d := fun i => i.val

/-- The specified graph and four additional links, with the other realization constraints of B. -/
def Auxiliary (shape : Plant → Prop) (g : Net) (p : Plant) : Prop :=
  (∃ a ∈ g.links, network p = attach g a.1) ∧
  Valid p ∧ CommonPeak p 2 ∧ rat p.depth = 1 ∧ Measured p ∧ shape p ∧ Contracts p

/-- The sufficiency assertions of B with a specified target shape.
The plant is chosen once for all prescribed rows, classes and real prices. -/
def RangeRealization (shape : Plant → Prop) : Prop :=
  ∀ (d : ℕ) (h β : ℚ), Room d h β → ∀ (withS : Bool) (q : Request d),
    Admissible h β withS q → ∀ g : Net, Bipartite g → g.links.length = d →
    ∃ p : Plant, Auxiliary shape g p ∧ Distinguished p (firstEdges d) ∧
      Realizes q (Fits h β withS p (firstEdges d)) ∧ ReserveMemory q p

/-! ## Shared endpoints and two pricing rules -/

/-- The ordered endpoints at edge position i. Only in-range positions are used. -/
def ends (g : Net) (i : ℕ) : ℕ × ℕ := g.links.getD i (0,0)

/-- Distinct edge positions, both present. -/
def PairIn (g : Net) (i j : ℕ) : Prop := i < g.links.length ∧ j < g.links.length ∧ i ≠ j

/-- Incidence includes a head meeting a tail, in either order. -/
def Incident (g : Net) (i j : ℕ) : Prop :=
  PairIn g i j ∧
    ((ends g i).1 = (ends g j).1 ∨ (ends g i).1 = (ends g j).2 ∨
     (ends g i).2 = (ends g j).1 ∨ (ends g i).2 = (ends g j).2)

/-- Two edges meet. No condition is imposed on the other weak components. -/
def Sharing (g : Net) : Prop := ∃ i j, Incident g i j

/-- Exactly the remaining edges, in the prescribed order. -/
def OtherEdges {d : ℕ} (g : Net) (a b : ℕ) (j : Pricing d) : Prop :=
  Function.Injective j ∧ ∀ e, (∃ i, j i = e) ↔ e < g.links.length ∧ e ≠ a ∧ e ≠ b

/-- Theorem D(2), two full-budget edges. Only regions and envelopes are prescribed.
The witness must have exactly the specified graph. -/
def TwoFull (shape : Plant → Prop) : Prop :=
  ∀ (d : ℕ) (h β : ℚ), Room d h β → ∀ (withS : Bool) (q : Request d),
    Admissible h β withS q → ∀ g : Net, Bipartite g → ∀ a b, Incident g a b →
    ∀ j : Pricing d, OtherEdges g a b j →
    ∃ p : Plant, network p = g ∧ BinaryDesign p j ∧ shape p ∧ Realizes q (Fits h β withS p j)

/-- The coordinatewise pricing change Φ in D(3). -/
def phi {d : ℕ} (x : Vec d) : Vec d := fun i => (1 + x i) / 2

/-- All edges are priced. The second identity closes in the full ambient space first. -/
def TransformedFits {d : ℕ} (h : ℚ) (withS : Bool) (p : Plant)
    (τ : Row) (D : RangeData d) : Prop :=
  ∀ X, Included withS X →
    pricedRegion p (firstEdges d) τ X ∩ phi '' box d h = phi '' D.U X ∧
    closure (pricedRegion p (firstEdges d) τ X) ∩ phi '' box d h = phi '' (box d h ∩ D.K)

/-- Theorem D(3), with a pair entering one receiver and no auxiliary or unpriced edge. -/
def AllPriced (shape : Plant → Prop) : Prop :=
  ∀ (d : ℕ) (h β : ℚ), Room d h β → ∀ (withS : Bool) (q : Request d),
    Admissible h β withS q → ∀ g : Net, Bipartite g → g.links.length = d →
    (∃ a b, PairIn g a b ∧ (ends g a).2 = (ends g b).2) →
    ∃ p : Plant, network p = g ∧ BinaryDesign p (firstEdges d) ∧ shape p ∧
      Realizes q (TransformedFits h withS p) ∧ ReserveMemory q p

/-! ## The allocation experiment and measurable selection -/

/-- The complete directed two-by-two network, in row-major edge order. -/
def squareNet : Net := ⟨4, [(0,2), (0,3), (1,2), (1,3)]⟩

/-- Common untransformed parameter interval. -/
def segment : Set ℝ := Icc (1/4) (3/4)

/-- The diagonal entries are x and the off-diagonal entries y. -/
def symmetricPrices (x y : ℝ) : Vec 4 :=
  fun i => if i.val = 0 ∨ i.val = 3 then x else y

/-- The logical line of minimal budgets (8.1). -/
def split (t : ℝ) := symmetricPrices t (1-t)

/-- The entire physical allocation (1.2). -/
def allocation (t : ℝ) : Vec 4 := phi (split t)

/-- Both row sums and both column sums are c. -/
def Margins (b : Vec 4) (c : ℝ) : Prop :=
  b 0 + b 1 = c ∧ b 2 + b 3 = c ∧ b 0 + b 2 = c ∧ b 1 + b 3 = c

/-- A non-Borel section on a minimal boundary segment, in the original auxiliary-tree pricing.
One and the same tuple is realized at both radii. -/
def BoundarySection (shape : Plant → Prop) : Prop :=
  ∃ (p : Plant) (D : RangeData 4), Auxiliary shape squareNet p ∧
    Distinguished p (firstEdges 4) ∧ Forgets p ∧
    D.K = upward (convexHull ℝ {split (1/4), split (3/4)}) ∧
    (∀ τ, Fits (3/4) (7/8) true p (firstEdges 4) τ D) ∧
    (∀ t ∈ segment, split t ∈ frontier D.K ∧ ∀ y ∈ D.K, y ≤ split t → y = split t) ∧
    ¬ MeasurableSet {t ∈ segment | split t ∈ D.U .A} ∧
    ¬ MeasurableSet (frontier D.K ∩ D.U .A)

/-- The four-edge feasibility section in the real parameter, for the chosen class and row. -/
def sectionSet (p : Plant) (τ : Row) (X : Kind) : Set ℝ :=
  {t ∈ segment | allocation t ∈ pricedRegion p (firstEdges 4) τ X}

/-- Code for a rational parameter on the allocation line. -/
def parameter (n : ℕ) : ℝ := (rat (Denumerable.ofNat Fraction n) : ℝ)

/-- Completeness with the plant fixed and only a rational parameter as input. -/
def HardLine (p : Plant) (τ : Row) : Prop :=
  ∀ X, CompleteOn (ordinaryLevel τ X) (fun n => parameter n ∈ segment)
    (fun n => parameter n ∈ sectionSet p τ X)

/-- At a fixed radius a single protocol achieves safety and all four displayed rates. -/
def AtSplit (p : Plant) (r t : ℝ) (s : Protocol p) : Prop :=
  SafeAt p s r ∧ Meets s (fill p (firstEdges 4) (allocation t))

/-- A successful calendar is the full collection of alphabet sizes of some successful protocol. -/
def Choosable (p : Plant) (r t : ℝ) (M : Calendar p) : Prop :=
  ∃ s : Protocol p, AtSplit p r t s ∧ s.clock = M

/-- A nondegenerate closed interval of uniformly feasible prices. -/
def selectorInterval : Set ℝ := Icc (7/16) (15/32)

/-- Every parameter works at r. There is no Borel choice of full calendars even at one. -/
def NoSelection (p : Plant) (r : ℝ) : Prop :=
  (∀ t ∈ selectorInterval, ∃ s : Protocol p, AtSplit p r t s) ∧
  ¬ ∃ f : selectorInterval → Calendar p, Measurable f ∧
    ∀ t, Choosable p 1 t.val (f t)

/-- Product Borel structure on the calendar and all entries of the padded discrete tables. -/
def ProtocolMeasurable {α : Type} [MeasurableSpace α] {p : Plant} (f : α → Protocol p) : Prop :=
  Measurable (fun x => (f x).clock) ∧
  (∀ e h, Measurable fun x => (f x).send e h) ∧
  ∀ v h, Measurable fun x => (f x).act v h

/-- Cantor space of infinite binary strings. -/
abbrev Bits := ℕ → Bool

/-- The relative Borel domain for decoding an arbitrary successful calendar. -/
def DecodingDomain (p : Plant) (ρ : Bits → ℝ) : Set (Bits × Calendar p) :=
  {a | Choosable p 1 (ρ a.1) a.2}

/-- Proposition 8.2(1). The closed relation may be arbitrary. Only its embedding and
conversions vary with the relation. Both maps use relative Borel structures. -/
def UniversalSelection (p : Plant) (r : ℝ) : Prop :=
  ∀ F : Set (Bits × (ℕ → ℕ)), IsClosed F →
    ∃ ρ : Bits → ℝ, Continuous ρ ∧ Function.Injective ρ ∧ (∀ z, ρ z ∈ Icc (1/3) (3/8)) ∧
      (∃ encode : F → Protocol p, ProtocolMeasurable encode ∧
        ∀ w, AtSplit p r (ρ w.val.1) (encode w)) ∧
      ∃ decode : DecodingDomain p ρ → (ℕ → ℕ), Measurable decode ∧
        ∀ w, (w.val.1, decode w) ∈ F

/-- One contractive binary plant, one joint target, depth one and no unpriced edges.
Both non-Borel sections and both clauses of Proposition 8.2 refer to this very plant. -/
def Experiment (shape : Plant → Prop) (p : Plant) : Prop :=
  Valid p ∧ network p = squareNet ∧ CommonPeak p 2 ∧ rat p.depth = 1 ∧
  shape p ∧ Contracts p ∧ (∀ τ, ¬ MeasurableSet (sectionSet p τ .A)) ∧
  ∃ r : ℝ, 1 < r ∧ NoSelection p r ∧ UniversalSelection p r

/-- One common plant for all eight reductions, and a possibly different bounded-memory
plant for the four reserve reductions. Both use exactly the matrix in (1.2). -/
def FourLinks (shape : Plant → Prop) : Prop :=
  (∀ t ∈ segment, Margins (allocation t) (3/2)) ∧
  (∃ p, Experiment shape p ∧ ∀ τ, HardLine p τ) ∧
  ∃ p, Experiment shape p ∧ Forgets p ∧ HardLine p .reserve

/-! ## Arbitrary computable slowdowns in Theorem C -/

/-- The fixed two-dimensional box used throughout §7.2. -/
def slowBox : Set (Vec 2) := box 2 (3/4)

/-- A rational polytope given by a finite vertex list, enlarged by the positive orthant. -/
def upperPolytope (v : List (RatVec 2)) : Set (Vec 2) :=
  upward (convexHull ℝ {x | ∃ q ∈ v, point q = x})

/-- One total algorithm for the Hausdorff approximants in the maximum norm.
Extended Hausdorff distance handles the unbounded sets without an infinity-to-zero convention. -/
def ComputableDescription (K : Set (Vec 2)) : Prop :=
  ∃ f : ℕ → List (RatVec 2), Computable f ∧ ∀ m, f m ≠ [] ∧
    Metric.hausdorffEDist (upperPolytope (f m)) K ≤ ENNReal.ofReal (tolerance m)

/-- A real linear functional attains its minimum uniquely at z on the full set K. -/
def ExposedAt (K : Set (Vec 2)) (z : Vec 2) : Prop :=
  z ∈ K ∧ ∃ a : Vec 2, ∀ x ∈ K, x ≠ z →
    (∑ i, a i * z i) < ∑ i, a i * x i

/-- The single program takes a pair (row, precision), both numbered from zero. -/
abbrev BoundArray := ℕ × ℕ → ℕ

/-- Eventual strict domination with a separate cutoff for each row. -/
def Dominates (A : BoundArray) (N : ℕ → ℕ) : Prop :=
  ∀ i, ∃ k₀, ∀ k ≥ k₀, A (i,k) < N k

/-- Every positive primitive recursive function occurs as an entire row. -/
def ContainsPR (A : BoundArray) : Prop :=
  ∀ f : ℕ → ℕ, Primrec f → (∀ k, 0 < f k) → ∃ i, ∀ k, A (i,k) = f k

/-- The only realization condition for the universal obstruction is equality of the
clipped closures for A. All remaining edges have budget one. -/
def RealizesClosure (K : Set (Vec 2)) (p : Plant) (j : Pricing 2) (τ : Row) : Prop :=
  BinaryDesign p j ∧ slowBox ∩ closure (pricedRegion p j τ .A) = slowBox ∩ K

/-- The exposed dyadic point may depend on the realization and on the row.
The quantifier over bounds includes noncomputable functions. -/
def Obstruction (A : BoundArray) (K : Set (Vec 2)) : Prop :=
  ∀ p j τ, RealizesClosure K p j τ →
    ∃ z ∈ slowBox ∩ K, Dyadic z ∧ ExposedAt K z ∧
      ∀ s : Protocol p, Attains p τ .A s (fill p j z) →
        ∀ N, WindowBound s (fill p j z) N → Dominates A N

/-- At each rational point a protocol may be chosen separately, on the same plant. -/
def AllRationals (K : Set (Vec 2)) (p : Plant) (j : Pricing 2) (τ : Row) (X : Kind) : Prop :=
  ∀ q : RatVec 2, point q ∈ slowBox ∩ K → point q ∈ pricedRegion p j τ X

/-- The upper set generated inside I by all rational points in I ∩ K. -/
def rationalUpper (K : Set (Vec 2)) : Set (Vec 2) :=
  {x | x ∈ slowBox ∧ ∃ q : RatVec 2, point q ∈ slowBox ∩ K ∧ point q ≤ x}

/-- Compatible nominal data for C(3). A occupies I ∩ K and all smaller classes
are assigned exactly the upper set generated by the rational points. -/
def compatibleTuple (K : Set (Vec 2)) : RangeData 2 :=
  ⟨K, fun X => if X = .A then slowBox ∩ K else rationalUpper K⟩

/-- All three conclusions use a single K for the given array. The shape restriction
only affects the realizing witness, never the universal obstruction or impossibility. -/
def SlowRegion (shape : Plant → Prop) : Prop :=
  ∀ A : BoundArray, Computable A → (∀ t, 0 < A t) →
    ∃ K : Set (Vec 2), K.Nonempty ∧ IsClosed K ∧ IsUpperSet K ∧
      Generated (7/8) K ∧ ComputableDescription K ∧ Obstruction A K ∧
      (∃ p j, shape p ∧ Forgets p ∧ ∀ τ,
        RealizesClosure K p j τ ∧ AllRationals K p j τ .D) ∧
      (ContainsPR A →
        (∀ p j, RealizesClosure K p j .base → ¬ AllRationals K p j .base .S) ∧
        NecessaryData (3/4) (7/8) true .base (compatibleTuple K))

/-! ## The rational circulation test for independent links -/

/-- A coded finite directed multigraph. The fields are vertex count, starting vertices,
and arcs with tail, head and a vector of binary costs. Arc positions distinguish parallel arcs. -/
abbrev TestGraph := ℕ × List ℕ × List (ℕ × ℕ × List ℕ)

/-- Arc positions of an enumerated test graph. -/
abbrev Arc (g : TestGraph) := Fin g.2.2.length

/-- Arc endpoints. -/
def endpoints (g : TestGraph) (a : Arc g) : ℕ × ℕ :=
  ((g.2.2.get a).1, (g.2.2.get a).2.1)

/-- The e-th cost is the logarithm of the required size, zero or one at binary peak. -/
def arcCost (g : TestGraph) (a : Arc g) (e : ℕ) : ℕ := (g.2.2.get a).2.2.getD e 0

/-- A well-formed d-dimensional test. The graph may have no start or no arcs. -/
def TestOK (d : ℕ) (g : TestGraph) : Prop :=
  (∀ v ∈ g.2.1, v < g.1) ∧ ∀ a ∈ g.2.2,
    a.1 < g.1 ∧ a.2.1 < g.1 ∧ a.2.2.length = d ∧ ∀ k ∈ a.2.2, k ≤ 1

/-- A directed path of length at least zero using only the indicated arcs. -/
def Via (g : TestGraph) (allowed : Arc g → Prop) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun u v => ∃ a, allowed a ∧ endpoints g a = (u,v))

/-- Vertices incident to at least one strictly positive arc. -/
def Active (g : TestGraph) (f : Arc g → ℚ) (v : ℕ) : Prop :=
  ∃ a, 0 < f a ∧ ((endpoints g a).1 = v ∨ (endpoints g a).2 = v)

/-- Reachability may use zero-flow arcs. Strong connectivity must use positive arcs. -/
def ConnectedSupport (g : TestGraph) (f : Arc g → ℚ) : Prop :=
  (∃ u ∈ g.2.1, ∃ v, Active g f v ∧ Via g (fun _ => True) u v) ∧
  ∀ u v, Active g f u → Active g f v → Via g (fun a => 0 < f a) u v

/-- The normalized nonnegative rational circulation in (9.1), with every cost constraint. -/
def Circulation (g : TestGraph) (b : List Fraction) : Prop :=
  ∃ f : Arc g → ℚ, (∀ a, 0 ≤ f a) ∧ (∑ a, f a) = 1 ∧
    (∀ v : Fin g.1,
      (∑ a, if (endpoints g a).1 = v.val then f a else 0) =
      (∑ a, if (endpoints g a).2 = v.val then f a else 0)) ∧
    (∀ e : Fin b.length, (∑ a, f a * (arcCost g a e.val : ℚ)) ≤ rat (b.get e)) ∧
    ConnectedSupport g f

/-- Uniform decidability of each individual finite rational test, including the support test. -/
def FlowDecidable : Prop :=
  ComputablePred (fun z : TestGraph × List Fraction => TestOK z.2.length z.1 ∧ Circulation z.1 z.2)

/-- A walk begins at a specified start and respects incidence at every step. -/
def Walk (g : TestGraph) (w : ℕ → Arc g) : Prop :=
  (endpoints g (w 0)).1 ∈ g.2.1 ∧ ∀ t, (endpoints g (w t)).2 = (endpoints g (w (t+1))).1

/-- A path is ultimately periodic as a sequence of arc positions. -/
def PeriodicTail {α : Type} (w : ℕ → α) : Prop :=
  ∃ a n : ℕ, 0 < n ∧ ∀ t ≥ a, w (t+n) = w t

/-- The first table has already checked tick zero. All later alphabet costs agree exactly. -/
def MatchesWalk {p : Plant} (s : Protocol p) (g : TestGraph) (w : ℕ → Arc g) : Prop :=
  ∀ t e, cost s e (t+1) = (arcCost g (w t) e.val : ℝ)

/-- The enumeration represents actual protocols, independently of budgets. Periodic tails
can be implemented by finite machines. Every safe reserve protocol has a corresponding walk. -/
def RepresentsWalks (p : Plant) (G : ℕ → TestGraph) : Prop :=
  (∀ i, TestOK p.links.length (G i) ∧
    ∀ w, Walk (G i) w → ∃ s : Protocol p, Safe p .reserve s ∧ MatchesWalk s (G i) w ∧
      (PeriodicTail w → FiniteState s)) ∧
  ∀ s : Protocol p, Safe p .reserve s → ∃ i w, Walk (G i) w ∧ MatchesWalk s (G i) w

/-- Rational nonnegative input with the correct number of entries. -/
def LegalPrices (p : Plant) (b : List Fraction) : Prop :=
  b.length = p.links.length ∧ 0 ≤ prices p b

/-- A graph with no shared endpoints has just isolated vertices, single edges and lone loops. -/
def IndependentPlant (p : Plant) : Prop :=
  Valid p ∧ CommonPeak p 2 ∧ ¬ Sharing (network p)

/-- One total enumeration by plant code and index. Its finite graphs do not see the budget.
Nonemptiness of the set of successful tests is equivalent to each membership question. -/
def FlowEnumeration : Prop :=
  FlowDecidable ∧ ∃ G : ℕ × ℕ → TestGraph, Computable G ∧
    ∀ n : ℕ, IndependentPlant (readPlant n) →
      RepresentsWalks (readPlant n) (fun i => G (n,i)) ∧
      ∀ b, LegalPrices (readPlant n) b → ∀ X,
        (prices (readPlant n) b ∈ region (readPlant n) .reserve X ↔
          ∃ i, Circulation (G (n,i)) b)

/-! ## Fixed graphs and reductions with a fixed price vector -/

/-- Agreement of all four reserve questions on rational vectors, including the edgeless case. -/
def RationalAgreement : Prop :=
  ∀ p, IndependentPlant p → ∀ b, LegalPrices p b → ∀ X Y,
    (prices p b ∈ region p .reserve X ↔ prices p b ∈ region p .reserve Y)

/-- Binary-peak plant on exactly g with all local data and target supplied as input. -/
def OnGraph (g : Net) (p : Plant) : Prop :=
  Valid p ∧ CommonPeak p 2 ∧ network p = g

/-- Completeness with the graph fixed and arbitrary legal rational budgets as part of the input.
All output plants of the reductions obey the indicated target restriction. -/
def GraphLevels (g : Net) (shape : Plant → Prop) (L : Kind → Level) : Prop :=
  ∀ X, CompleteWith (L X) (fun n => Input n ∧ OnGraph g (plantPart n))
    (FeasibleInput .reserve X) (fun n => shape (plantPart n))

/-- Fixed full allocation indexed by edge position. Only the plant code varies. -/
def FixedLevels (g : Net) (shape : Plant → Prop) (L : Kind → Level) (b : ℕ → ℚ) : Prop :=
  ∀ X, CompleteWith (L X) (fun n => OnGraph g (readPlant n))
    (fun n => (fun e : Edge (readPlant n) => (b e.val : ℝ)) ∈ region (readPlant n) .reserve X)
    (fun n => shape (readPlant n))

/-- Lower bounds on every nonempty graph of independent pairs, including one edge or one loop.
The fixed zero vector already suffices. -/
def IndependentLevels (shape : Plant → Prop) : Prop :=
  ∀ g : Net, GraphOK g → g.links ≠ [] → ¬ Sharing g →
    GraphLevels g shape (fun _ => Sigma1) ∧ FixedLevels g shape (fun _ => Sigma1) (fun _ => 0)

/-- Three quarters on the selected pair and zero on each remaining edge. -/
def pairPrice (a b e : ℕ) : ℚ := if e = a ∨ e = b then 3/4 else 0

/-- Theorem E, including a single incident pair chosen outside all four reductions.
Ordered pairs cannot repeat. Loops and oppositely directed edges are permitted. -/
def Dichotomy (shape : Plant → Prop) : Prop :=
  RationalAgreement ∧ IndependentLevels shape ∧
  ∀ g : Net, GraphOK g → g.links ≠ [] → g.links.Nodup → Sharing g →
    GraphLevels g shape (ordinaryLevel .reserve) ∧
    ∃ a b, Incident g a b ∧ FixedLevels g shape (ordinaryLevel .reserve) (pairPrice a b)

/-! ## Cumulative excess and the logarithmic gap -/

/-- A rational linear combination of binary logarithms. The argument is stored minus one. -/
abbrev LogCode := List (Fraction × ℕ)

/-- Evaluate the expression using only logarithms of positive integers. -/
def logValue (b : LogCode) : ℝ :=
  (b.map fun t => (rat t.1 : ℝ) * Real.logb 2 ((t.2 : ℝ) + 1)).sum

/-- A fixed expression, or permission to choose one finite common bound. -/
inductive Excess where
  | fixed (b : LogCode)
  | someFinite

/-- The smallest positive cost gap (11.2) at a common peak P. -/
def gap (P : ℕ) : ℝ := Real.logb 2 (P : ℝ) - Real.logb 2 ((P-1 : ℕ) : ℝ)

/-- Which real values of B may be used under this specification. -/
def Allows (b : Excess) (B : ℝ) : Prop :=
  0 ≤ B ∧ match b with
    | .fixed c => B = logValue c
    | .someFinite => True

/-- The hard cumulative constraint (11.1), at all starts and all positive lengths. -/
def Bucket {p : Plant} (s : Protocol p) (R : Budget p) (B : ℝ) : Prop :=
  ∀ e a n, 0 < n → blockCost (cost s e) a n ≤ (n : ℝ) * R e + B

/-- The same protocol meets the usual type, safety and rate requirements and the hard cap.
A finite B is chosen once, outside the quantifiers over links and windows. -/
def burstRegion (p : Plant) (τ : Row) (X : Kind) (b : Excess) : Set (Budget p) :=
  {R | ∃ (s : Protocol p) (B : ℝ), Allows b B ∧ Attains p τ X s R ∧ Bucket s R B}

/-- Equality of the two computable regions on all real vectors, for both bound conventions. -/
def SameComputable : Prop :=
  ∀ (p : Plant) (P : ℕ), Valid p → CommonPeak p P → ∀ τ b,
    burstRegion p τ .C b = burstRegion p τ .D b

/-! ## Finite bases and uniformity below the gap -/

/-- One coordinate of a base is a rational multiple of B plus a logarithmic expression. -/
abbrev BaseEntry := Fraction × LogCode

/-- Finite list of vectors. Each vector has one coded entry per edge. -/
abbrev BasisCode := List (List BaseEntry)

/-- The base represented by a row of a code. Missing coordinates are separately excluded. -/
def baseVector (p : Plant) (B : ℝ) (row : List BaseEntry) : Budget p :=
  fun e =>
    let x := row.getD e.val ((0,0),[])
    (rat x.1 : ℝ) * B + logValue x.2

/-- Exact finite basis, including the empty region. The logarithms other than B
use arguments at most P. Each displayed vector is minimal in the componentwise order. -/
def IsBasis (p : Plant) (P : ℕ) (B : ℝ) (U : Set (Budget p)) (F : BasisCode) : Prop :=
  (∀ row ∈ F, row.length = p.links.length ∧
    ∀ c ∈ row, ∀ t ∈ c.2, t.2 + 1 ≤ P) ∧
  U = upward {x | ∃ row ∈ F, x = baseVector p B row} ∧
  ∀ row ∈ F, ∀ y ∈ U, y ≤ baseVector p B row → y = baseVector p B row

/-- Existence of bases and decidability of rational membership separately for each fixed plant. -/
def SmallFixed (shape : Plant → Prop) : Prop :=
  ∀ (P : ℕ) (c : LogCode), 2 ≤ P → 0 ≤ logValue c → logValue c < gap P →
    ∀ p : Plant, Valid p → CommonPeak p P → shape p → ∀ τ X,
      let U := burstRegion p τ X (.fixed c)
      IsClosed U ∧ (∃ F, IsBasis p P (logValue c) U F) ∧
      ComputablePred (fun b : List Fraction => LegalPrices p b ∧ prices p b ∈ U)

/-- At zero excess a total algorithm takes the common peak and the plant code. -/
def ZeroBases : Prop :=
  ∀ τ X, ∃ f : ℕ × ℕ → BasisCode, Computable f ∧
    ∀ P n, Valid (readPlant n) → CommonPeak (readPlant n) P →
      IsBasis (readPlant n) P 0 (burstRegion (readPlant n) τ X (.fixed [])) (f (P,n))

/-- For every positive subthreshold expression even restricting the input targets to
the specified shape does not allow one algorithm to compute the bases. -/
def NoUniformBases (shape : Plant → Prop) : Prop :=
  ∀ (P : ℕ) (c : LogCode), 2 ≤ P → 0 < logValue c → logValue c < gap P →
    ∀ τ X, ¬ ∃ f : ℕ → BasisCode, Computable f ∧
      ∀ n, Valid (readPlant n) → CommonPeak (readPlant n) P → shape (readPlant n) →
        IsBasis (readPlant n) P (logValue c)
          (burstRegion (readPlant n) τ X (.fixed c)) (f n)

/-- The finite-basis and uniformity clauses of F(1). -/
def BelowGap (shape : Plant → Prop) : Prop :=
  SmallFixed shape ∧ ZeroBases ∧ NoUniformBases shape

/-! ## The four rows of Theorem F -/

/-- Complete levels under a fixed bound and under existence of a finite bound.
C and D have equal regions and both are included among the decision problems. -/
def burstLevel (b : Excess) (τ : Row) (X : Kind) : Level :=
  match X, τ, b with
  | .A, .base, .fixed _ => Pi1
  | .A, _, _ => Sigma2
  | .C, _, _ => Sigma3
  | .D, _, _ => Sigma3
  | .S, .base, _ => Sigma2
  | .S, .reserve, _ => Sigma1

/-- Completeness with the plant and all rational prices as input for the chosen peak. -/
def BurstLevels (shape : Plant → Prop) (P : ℕ) (b : Excess) : Prop :=
  ∀ τ X, CompleteWith (burstLevel b τ X)
    (fun n => Input n ∧ CommonPeak (plantPart n) P)
    (fun n => inputRate n ∈ burstRegion (plantPart n) τ X b)
    (fun n => shape (plantPart n))

/-- The four variable links form a directed two-by-two square. Additional edges are allowed. -/
def SquareIn (p : Plant) (j : Pricing 4) : Prop :=
  Distinguished p j ∧ ∃ u v w z : ℕ, [u,v,w,z].Nodup ∧
    ends (network p) (j 0) = (u,w) ∧ ends (network p) (j 1) = (u,z) ∧
    ends (network p) (j 2) = (v,w) ∧ ends (network p) (j 3) = (v,z)

/-- Only the four index prices vary. Every other edge retains its fixed rational budget. -/
def indexPrices (p : Plant) (j : Pricing 4) (b : Edge p → ℚ) (T : ℚ) (t : ℝ) : Budget p :=
  fun e => if h : ∃ i, j i = e.val then symmetricPrices t (T-t) (Classical.choose h) else b e

/-- One plant per pair (P,B) for both fixed-bound rows. The same square, background prices
and rational margin T work for all eight reductions. -/
def FixedBurstPlant (shape : Plant → Prop) (P : ℕ) (c : LogCode) : Prop :=
  ∃ (p : Plant) (j : Pricing 4) (b : Edge p → ℚ) (T : ℚ),
    Valid p ∧ CommonPeak p P ∧ shape p ∧ SquareIn p j ∧ 0 ≤ b ∧ 0 < T ∧
    (∀ t ∈ Icc (0 : ℝ) (T : ℝ), Margins (extractRates p j (indexPrices p j b T t)) T) ∧
    ∀ τ X, CompleteOn (burstLevel (.fixed c) τ X)
      (fun n => parameter n ∈ Icc (0 : ℝ) (T : ℝ))
      (fun n => indexPrices p j b T (parameter n) ∈ burstRegion p τ X (.fixed c))

/-- One plant for the two rows with unspecified finite excess. Only rational budgets vary. -/
def FiniteBurstPlant (shape : Plant → Prop) (P : ℕ) : Prop :=
  ∃ p : Plant, Valid p ∧ CommonPeak p P ∧ shape p ∧
    ∀ τ X, CompleteOn (burstLevel .someFinite τ X)
      (fun n => LegalPrices p (Denumerable.ofNat (List Fraction) n))
      (fun n => prices p (Denumerable.ofNat (List Fraction) n) ∈ burstRegion p τ X .someFinite)

/-- F(2). Equality at the gap is included. The last two rows include binary peaks. -/
def AtGapOrFinite (shape : Plant → Prop) : Prop :=
  ∀ P : ℕ, 2 ≤ P →
    (∀ c : LogCode, 0 ≤ logValue c → gap P ≤ logValue c →
      BurstLevels shape P (.fixed c) ∧ FixedBurstPlant shape P c) ∧
    BurstLevels shape P .someFinite ∧ FiniteBurstPlant shape P

/-- A single decision procedure over encoded plants with a common peak, when B is zero. -/
def ZeroDecision : Prop :=
  ∀ τ X, ComputablePred (fun n => Input n ∧ (∃ P, CommonPeak (plantPart n) P) ∧
    inputRate n ∈ burstRegion (plantPart n) τ X (.fixed []))

/-- F(3). Plant input allows every strictly positive fixed bound, also when P = 2. -/
def VariablePlant (shape : Plant → Prop) : Prop :=
  ZeroDecision ∧ ∀ (P : ℕ) (c : LogCode), 2 ≤ P → 0 < logValue c → BurstLevels shape P (.fixed c)

end Attainable
end
