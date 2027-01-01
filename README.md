# TemporalFiber

Lean proofs accompanying Ayu Tukimiya, [*Exact sampling and Markov degree for binary panels with fixed margins and adjacent overlaps*](paper/main.pdf).

A binary panel records a sequence of zeros and ones for each labelled row. Fix the row sums, column sums and the number of rows with a one in both columns of each adjacent pair. The resulting set of panels is a *fiber*. The proofs study how to count its elements, draw one uniformly and connect its elements by moves that preserve these constraints.

## Build and check

Install Lean through [elan](https://github.com/leanprover/elan). The project pins Lean and mathlib to 4.37.1. Run these commands from the repository root.

```sh
lake exe cache get
lake build TemporalFiber
```

[TemporalFiber.lean](TemporalFiber.lean) imports the full development. To check one part, use e.g. `lake build TemporalFiber.MinimumBox`. After building the full library, run `bash scripts/check.sh` for the axiom audit and kernel replay. It checks each module once, sequentially.

The release audit covered 15,363 constants in 116 modules, including private and auxiliary declarations. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. Kernel replay succeeded for every module.

## Guide to the proofs

The links below open Lean source files. The theorem statements give the precise hypotheses.

| Paper | Entry points | Scope |
|---|---|---|
| Conditional tests | [ConditionalTest](TemporalFiber/ConditionalTest.lean) | Upper-rank test with ties under the conditional sampling assumptions. |
| Theorem 1 | [MinimumBox](TemporalFiber/MinimumBox.lean) | Greedy volume optimality under local feasibility for at least two columns. |
| Theorem 2 | [DenseRun](TemporalFiber/DenseRun.lean), [PrefixDecode](TemporalFiber/PrefixDecode.lean) | Counts and unranking with individual pins. Sampling requires a nonempty fiber and independent fair bits. |
| Compressed input | [SparseReach](TemporalFiber/SparseReach.lean), [SparseRun](TemporalFiber/SparseRun.lean) | Positive block lengths, reachable states, weighted counts and ranks. Expanding the output incurs a separate cost. |
| Proposition 3 | [GridRun](TemporalFiber/GridRun.lean), [StreamDecode](TemporalFiber/StreamDecode.lean) | Finite differences, repeated counting and storage reuse. |
| Proposition 4 | [GroupDP](TemporalFiber/GroupDP.lean), [ColumnRun](TemporalFiber/ColumnRun.lean) | Labelled suffixes, grouped counts, allocation bounds and average sampling charges over successful ranks. |
| Theorem 5 | [LiveForward](TemporalFiber/LiveForward.lean), [LiveWork](TemporalFiber/LiveWork.lean), [TaggedWindows](TemporalFiber/TaggedWindows.lean) | Propagation on a given graph, joint 010 and 101 counts and endpoint constraints. |
| Theorem 6 and Corollary 7 | [StandardHardness](TemporalFiber/StandardHardness.lean), [StandardObserved](TemporalFiber/StandardObserved.lean) | Counting and decision completeness in the formal machine model. The stated exact or approximate sampler hypotheses imply NP = RP. |
| Theorem 8 and Lemmas 9–11 | [Lower](TemporalFiber/Lower.lean), [Upper](TemporalFiber/Upper.lean), [LabelMoves](TemporalFiber/LabelMoves.lean) | Exponential lower bounds for both models. The exponential upper bound concerns the interval model. |
| Corollary 12 | [Curvature](TemporalFiber/Curvature.lean), [Graphs](TemporalFiber/Graphs.lean) | Curvature constraints and the labelled forest construction. |

### Reading the cost bounds

The random-access model charges for address lengths, arithmetic, reads and writes. Space bounds use the peak storage of the specified buffers. Several hypotheses matter when applying these bounds.

- The dense setup bound assumes a prepared pin table. The core dense and streaming results require at least two columns, local feasibility and consistent totals. Preprocessing handles degenerate inputs separately.
- Sparse lookup uses array-style access at the specified prices. Column sampling uses precomputed cumulative tables shared across draws.
- The reversal propagation bound assumes the live transition graph and completion counts are available. It excludes the cost of finding that graph.

These component results do not give a single machine execution theorem from an arbitrary request stream through early returns and restoration of constant rows. They do not certify a Python implementation or measured runtime. The empirical study, seeded simulations, input files and numerical results are outside the formalization.

## Paper and attribution

The [TeX source](paper/main.tex) includes a section describing the formalization. To rebuild the PDF, run `tectonic main.tex` in `paper/`.

All Lean source files (`*.lean`) are licensed under the [Apache License 2.0](LICENSE). This license statement covers the Lean sources only. The machine and tableau developments adapt material from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Computability/Complexity). Attribution and modification notes appear in the individual files.
