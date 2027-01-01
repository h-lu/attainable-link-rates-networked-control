# Attainable Link Rates for Robust Invariance in Networked Control

[![Lean verification](https://github.com/h-lu/attainable-link-rates-networked-control/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/attainable-link-rates-networked-control/actions/runs/52027042222)

**Formalization scope:** 18 frozen target declarations of Theorems A–G passed official verification. [official run](https://github.com/h-lu/attainable-link-rates-networked-control/actions/runs/52027042222).

**Haibo Lu** · Shanghai Institute of Technology

[Zenodo DOI (v1.0.0)](https://doi.org/10.5281/zenodo.25549528) · [Hexagon (v1)](https://hexagonmath.org/2612.06362v1) · [Read the paper (PDF, 60 pages)](Attainable-Link-Rates.pdf) · [Complete LaTeX and reproducibility archive](Attainable-Link-Rates-reproduction.zip) · [Reproduction instructions](reproduction/README.md)

## The problem

How should communication capacity be distributed across individual links to let a disturbed networked control system remain safely inside a joint target? An aggregate bandwidth budget does not answer this question: two sensors may observe different parts of the state, and a link with ample capacity cannot necessarily substitute for another.

The paper studies discrete-time polynomial plants with rational data, finite observations and actions, independently bounded disturbances, and predetermined per-link alphabet costs. A feasible protocol must maintain a prescribed positive safety depth and satisfy every link's worst long-window average rate constraint. The paper distinguishes arbitrary protocols, computable protocols, computable protocols with computable window bounds, and finite-state protocols, both at a prescribed disturbance radius and with a reserve.

## Main results

### Exact complexity on a fixed four-link network (Theorem A)

For rational data and budgets, the decision problem is complete at these levels under computable many-one reductions:

| Safety requirement | Arbitrary | Computable | Computable window bound | Finite-state |
| --- | --- | --- | --- | --- |
| Prescribed radius | $\Sigma^1_1$ | $\Sigma^0_4$ | $\Sigma^0_3$ | $\Sigma^0_2$ |
| Disturbance reserve | $\Sigma^1_1$ | $\Sigma^0_4$ | $\Sigma^0_3$ | $\Sigma^0_1$ |

The four complexity levels are realized by a **single plant on two sources and two sinks** with binary peaks and one ellipsoidal target. Its budget matrix is

$$R(t)=\frac12\begin{pmatrix}1+t & 2-t\\ 2-t & 1+t\end{pmatrix},\qquad \tfrac14\le t\le\tfrac34.$$

Every row and column sum stays equal to $3/2$. Changing only the link allocation can produce these complexity levels. For arbitrary protocols the feasible real parameter set can be non-Borel; even a wholly feasible interval with a common disturbance reserve can lack a Borel selection of successful alphabet schedules.

### Joint characterization of attainable rate regions (Theorem B)

The four regions in the full budget space have a common convex closure. For binary peaks, with the designated auxiliary links at peak, the theorem gives an exact joint characterization on subpeak boxes with a disturbance reserve. It also gives an exact characterization at the prescribed radius for rational polyhedral closures, and joint prescriptions under the stated conditions. This separates the geometry of the closure from the logical complexity of attaining its boundary.

### Sharp window-bound and graph phenomena (Theorems C–E)

- A computably described closed rate region can contain an exposed rational point at which **every** valid rate-window bound eventually dominates every function in a prescribed uniformly computable array (Theorem C).
- Theorem D provides a finite-graph and rational-circulation reduction for disjoint communication pairs, and gives implementations using shared communication endpoints.
- The graph dichotomy (Theorem E) is exact for binary peaks, rational budgets and a disturbance reserve. If no two edges share an endpoint, the four feasibility problems coincide; if two share an endpoint, all four complexity levels in the reserve row occur as the plant varies, already at a fixed budget vector.

### Cumulative excess and joint convex targets (Theorems F–G)

For a common peak $P$, the smallest positive gap between the alphabet costs $\log_2 m$ is the sharp threshold for a universal finite basis of minimal rate vectors under a hard cumulative excess bound. Theorem G implements the comparisons with rational ellipsoidal joint targets, including the fixed four-link construction, within the stated dimension and information-pattern conditions.

## Proof ideas

- **Finite tables and circulation:** safe finite tables yield the common convex closure through time sharing; strictly positive disturbance reserve enables finite certificates and rational circulation tests on independent communication pairs.
- **Computation enforced by physical safety:** independently queried rows of a computation are compared through the joint target; finite-prefix costs and reset mechanisms preserve all long-window constraints.
- **Exact allocation and no spare channel:** a prepaid, interrupted-frame construction implements the comparisons on the four priced edges themselves, holding row and column totals constant. Recovery of witnesses from successful calendars gives the complexity lower bounds and the Borel-selection obstruction.
- **Geometry and robustness:** joint ellipsoidal targets, exact finite-alphabet comparisons, contraction estimates and finite-time forgetting constructions establish the stated realizations.

If reading only one place, start with **[page 2, Theorem A and equation (1.2)](Attainable-Link-Rates.pdf#page=2)**. The central implementation argument is **[page 38, equation (9.4)](Attainable-Link-Rates.pdf#page=38)**.

## Reproduce the finite checks

Unpack the source archive or enter `reproduction/`. The source includes all LaTeX, the embedded drawings, eight exact Python verification suites and the regression record. A standard TeX Live installation and Python suffice.

```sh
cd reproduction
sha256sum -c SHA256SUMS
python3 -B build.py --check
python3 -B verification/run.py
```

The paper contains the analytical proofs and an AI-use declaration. The finite checks independently reproduce the specified finite identities and examples, not a formal proof assistant certificate.

Paper and LaTeX manuscript: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). Accompanying scripts and data are provided for reproducibility.


## Lean formalization



**18/18 main targets proved.** The 18 frozen targets of Theorems A–G for attainable link rates in networked control. The exact proof declarations have been checked locally using Lean checker, Con-Ron and NanoDa, with only the three standard Lean axioms.

- [Lean source and reproduction guide](formalization/README.md)
- [Exact proof-source manifest](formalization/PROOF-SOURCES.sha256)
- [Formalization metadata](formalization/formalization.yaml)
- [Continuous integration](https://github.com/h-lu/attainable-link-rates-networked-control/actions/workflows/lean.yml)

Original Lean source is released under Apache-2.0; the original paper and other assets retain their existing terms.
