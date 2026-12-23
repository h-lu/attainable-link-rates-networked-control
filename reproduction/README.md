# Attainable Link Rates for Robust Invariance in Networked Control

This package contains the English manuscript, the complete LaTeX sources and exact finite checks. It is the public 60-page preprint and accompanying reproducibility package. The eight finite checks illustrate the constructions; the mathematical proofs are in the manuscript.

**Start with [Theorem A and equation (1.2)](paper.pdf#page=2) on page 2.** The same two-by-two network gives the different complexity levels when only the split of its link budgets is changed. Every row and column sum is fixed. [Figure 2](paper.pdf#page=38) shows how these four links can also carry the verification traffic.

## Reading paths

- Sections 2 and 3 give the information pattern, all disturbance and window quantifiers, and the [range theorem](paper.pdf#page=9). The common closure is taken before cutting down to the box. For a disturbance reserve, the four attainable regions have a joint characterization on subpeak binary boxes with the other links at peak.
- Sections 4 to 6 prove the realization and separate the role of physical storage. Section 7 identifies an additional obstruction for a prescribed radius. Its positive distance-approximation criterion does not settle the general finite-state case.
- [Section 8.2](paper.pdf#page=27) explains why, even on a subinterval with one disturbance reserve for all budgets, a Borel choice of alphabet schedules can be impossible. Section 9 gives the reachable, strongly connected support criterion for circulations and the implementation without auxiliary links. Theorem E in Section 10 gives the graph dichotomy for rational binary budgets with a disturbance reserve, varying the plant on a fixed graph.
- [Section 11](paper.pdf#page=44) treats a hard bound on cumulative excess. Section 12 implements the comparisons by one ellipsoidal joint target. The dimension of the construction is unrestricted.

## Building and checking

Use a local TeX installation with pdfLaTeX, AMS classes, Latin Modern, microtype, booktabs, enumitem, mathtools, TikZ and hyperref. No BibTeX, external figures, network connection or shell escape are required. From the package root, run

```sh
python3 -B build.py
python3 -B verification/run.py
```

The build uses four passes with a fixed epoch. It creates its own `work/build/` directory and writes `paper.pdf`. The main input is [source/main.tex](source/main.tex). The references and both drawings are included in the TeX files. See [verification/README.md](verification/README.md) for the exact scope of the finite checks. Only the Python standard library is needed for these scripts.

To verify an unmodified copy against its supplied checksums before rebuilding, run

```sh
sha256sum -c SHA256SUMS
python3 -B build.py --check
```

The second command compares the rendered bytes with the supplied PDF without replacing it. TeX and font versions can change the bytes. The checked environment used pdfTeX 1.40.28 with TeX Live 2025, amsart 2.20.6, Latin Modern 1.6.1, mathtools 1.31, microtype 3.2d, booktabs 1.61803398, enumitem 3.11, PGF/TikZ 3.1.11a, hyperref 7.01o and Python 3.14.4. These standard packages are prerequisites and are not bundled. The PDF and source retain the public author byline and the manuscript's AI-use disclosure. No local review files, workspace paths, machine logs, credentials or third-party PDFs are required.
