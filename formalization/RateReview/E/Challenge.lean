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
# Theorem E. Fixed-graph dichotomy for rational budgets with reserve

On any fixed simple directed graph with edges, including loops and reverse pairs, the
complexity of rational feasibility changes when two edges meet. A single rational vector
witnesses all four lower bounds in that case, with three quarters on two incident edges and
zero elsewhere.

Independent statement for review. Only the final theorem bodies are placeholders.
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

/-! ## The rational circulation test for independent links -/

/-- Rational nonnegative input with the correct number of entries. -/
def LegalPrices (p : Plant) (b : List Fraction) : Prop :=
  b.length = p.links.length ∧ 0 ≤ prices p b

/-- A graph with no shared endpoints has just isolated vertices, single edges and lone loops. -/
def IndependentPlant (p : Plant) : Prop :=
  Valid p ∧ CommonPeak p 2 ∧ ¬ Sharing (network p)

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

/-! ## Review targets -/

/-- Theorem E. On every fixed nonempty simple directed graph the reserve levels
depend on endpoint sharing. In the sharing case one choice of two incident edges
at three quarters, with zero elsewhere, works for every class. -/
theorem theorem_E :
  Dichotomy Valid := by
  sorry

end Attainable
end
