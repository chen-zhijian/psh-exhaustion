# Plurisubharmonic exhaustions in Lean 4

A partial formalization of Zhijian Chen and Bo Xiao, [*Regularity of plurisubharmonic exhaustions and related problems*](https://arxiv.org/abs/2612.09791v1), [version 1, PDF](https://arxiv.org/pdf/2612.09791v1).

**Scope.** The project proves mathematical implications under explicit hypotheses. The main theorems still need realizations of the geometry and analysis on actual complex spaces. [STATUS.md](STATUS.md) describes what is proved for each numbered result. The code uses Lean 4.24.0 and its standard library. There are no third-party dependencies.

[Single-file Lean source](ChenXiao261209791.lean) · [Proof status by theorem](STATUS.md) · [Theorem index](Theorems.csv)

## Reproduce the checks

From the repository root, run `cd verification/lean`. With Lean 4.24.0 and Lake on your path, run

```sh
lake build
lake env lean Inspect.lean
lake env lean Audit.lean
```

The first command builds the library. The second displays selected theorem types and expands key input structures. The last command audits theorem and definition dependencies in the `ChenXiao` namespace, including automatically generated declarations. It rejects unsafe declarations, project axioms and dependencies on axioms outside `propext`, `Classical.choice` and `Quot.sound`. A proof that used `sorry` would depend on `sorryAx` and fail this check.

For a combined check with Python 3.10 or later, run

```sh
python verify.py --standalone ChenXiao261209791.lean
```

This also creates and checks a single source file, then regenerates [Theorems.csv](Theorems.csv). The CSV lists the 327 explicit theorem declarations from the 18 source modules. Its module references are a reading guide. The last column reports foundational axioms. To inspect mathematical hypotheses, read the theorem type and the structures it consumes. The CSV excludes compiler-generated declarations.

For the single source alone, `lean ChenXiao261209791.lean` suffices with Lean 4.24.0. The file contains all 18 modules in dependency order. Keep the original project if you want to edit individual modules or run the audit.

## Where to start

A useful first proof to read is `Analysis.DiscResolution.equivalence` in [Disc.lean](ChenXiao/Disc.lean). It concerns (i) and (ii) of Theorem 1.3. It can be studied independently of the regularization argument. To inspect it interactively, create a file at the project root with the following commands.

```lean
import ChenXiao
open ChenXiao

#print Analysis.Domain
#print Analysis.Psh
#print Analysis.DiscResolution
#check Analysis.DiscResolution.equivalence
#print axioms Analysis.DiscResolution.equivalence

#print Results.Canonical
#check Results.Canonical.theorem11
#check Results.Canonical.theorem12
#check theorem13
#check theorem14
```

For Theorem 1.1, trace `Results.Canonical.theorem11` back through `Regularity.threefold` and `exhaustionGap`. One direction glues an exhaustion from metric weights. The obstruction uses a hypothetical differentiable exhaustion to construct weights, extracts a first jet, and contradicts nonsplitting. The canonical-bundle case uses a residue calculation. The selected geometric data occur in `Results.Canonical` and `Residue.Geometry`.

For Theorem 1.3, the two alternatives in `Surface.Separation.alternative` are the key step after descent. For Theorem 1.4, start with `FiberGeometry.stages` and examine the quotient construction in `Stein.Tower`.

## Reading notes

| Topic | Notes |
|---|---|
| Ruled surface, first jets, canonical-bundle specialization | [Grauert](Grauert.md), [Residue](Residue.md) |
| Radial profiles, gluing of norms, projective completion | [Radius](Radius.md), [Bundle](Bundle.md), [Projective](Projective.md) |
| Modification over a point | [Modification](Modification.md) |
| Surface regularization and descent | [Surface](Surface.md), [Boundary](Boundary.md) |
| Holomorphic convexity over Stein spaces | [Stein](Stein.md) |

Each note describes the inputs of its own module. Some are discharged by other modules, as explained in [STATUS.md](STATUS.md). The files `Inspect.lean` and `Audit.lean` are verification utilities and are excluded from the 18-module count.
