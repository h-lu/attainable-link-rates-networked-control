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
# Theorem F. A sharp threshold for cumulative excess

Under an affine bound on all intervals, small fixed excess gives finite bases for each plant
and the zero bound gives a uniform algorithm. At and above the logarithmic gap, four variable
budgets on one plant attain the complete levels. The result includes unspecified finite excess,
input plants, the binary case and equality of the two computable regions.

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

/-- Σ⁰₂ with a total decidable matrix. -/
def Sigma2 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ × ℕ → Prop, ComputablePred T ∧ ∀ n, P n ↔ ∃ a, ∀ b, T (n,a,b)

/-- Σ⁰₃ with a total decidable matrix. -/
def Sigma3 (P : ℕ → Prop) : Prop :=
  ∃ T : ℕ × ℕ × ℕ × ℕ → Prop, ComputablePred T ∧
    ∀ n, P n ↔ ∃ a, ∀ b, ∃ c, T (n,a,b,c)

/-- Completeness on admissible inputs. The upper bound rejects malformed inputs.
Every reduction is total and lands in the specified subfamily even on negative instances. -/
def CompleteWith (L : Level) (valid yes landing : ℕ → Prop) : Prop :=
  L (fun n => valid n ∧ yes n) ∧
  ∀ P, L P → ∃ f : ℕ → ℕ, Computable f ∧
    ∀ n, valid (f n) ∧ landing (f n) ∧ (P n ↔ yes (f n))

/-- Completeness without a further restriction on the image of the reductions. -/
def CompleteOn (L : Level) (valid yes : ℕ → Prop) : Prop :=
  CompleteWith L valid yes (fun _ => True)

/-! ## Distinguished coordinates, finite tables and the ambient envelope -/

/-- Edge positions in the order in which the d budgets are varied. -/
abbrev Pricing (d : ℕ) := Fin d → ℕ

/-- The priced edges exist and are pairwise distinct. -/
def Distinguished {d : ℕ} (p : Plant) (j : Pricing d) : Prop :=
  Function.Injective j ∧ ∀ i, j i < p.links.length

/-- Read the selected coordinates of a full rate vector. -/
def extractRates {d : ℕ} (p : Plant) (j : Pricing d) (r : Budget p) : Vec d :=
  fun i => (List.ofFn r).getD (j i) 0

/-- Upper closure in the full ambient order. It sends the empty set to the empty set. -/
def upward {α : Type} [Preorder α] (s : Set α) : Set α := {x | ∃ y ∈ s, y ≤ x}

/-! ## Shared endpoints and two pricing rules -/

/-- The ordered endpoints at edge position i. Only in-range positions are used. -/
def ends (g : Net) (i : ℕ) : ℕ × ℕ := g.links.getD i (0,0)

/-! ## The allocation experiment and measurable selection -/

/-- The diagonal entries are x and the off-diagonal entries y. -/
def symmetricPrices (x y : ℝ) : Vec 4 :=
  fun i => if i.val = 0 ∨ i.val = 3 then x else y

/-- Both row sums and both column sums are c. -/
def Margins (b : Vec 4) (c : ℝ) : Prop :=
  b 0 + b 1 = c ∧ b 2 + b 3 = c ∧ b 0 + b 2 = c ∧ b 1 + b 3 = c

/-- Code for a rational parameter on the allocation line. -/
def parameter (n : ℕ) : ℝ := (rat (Denumerable.ofNat Fraction n) : ℝ)

/-! ## The rational circulation test for independent links -/

/-- Rational nonnegative input with the correct number of entries. -/
def LegalPrices (p : Plant) (b : List Fraction) : Prop :=
  b.length = p.links.length ∧ 0 ≤ prices p b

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

/-! ## Review targets -/

/-- Theorem F(1). Below the gap the eight regions have finite closed orthant bases
and each fixed plant admits rational decisions. Exactly zero allows uniform bases. -/
theorem theorem_F1 :
  BelowGap Valid := by
  sorry

/-- Theorem F(2). The fixed-bound rows include equality at the gap, with four variable
prices and constant margins on one plant. The unspecified finite-bound rows also
admit a common fixed plant. -/
theorem theorem_F2 :
  AtGapOrFinite Valid := by
  sorry

/-- Theorem F(3) and the C = D clause of F(2). The plant-input problems have the
fixed-bound levels for every positive bound, already at binary peak. Zero is
uniformly decidable. C and D coincide on real budgets. -/
theorem theorem_F3 :
  VariablePlant Valid ∧ SameComputable := by
  sorry

end Attainable
end
