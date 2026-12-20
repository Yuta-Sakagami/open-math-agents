# Incompressible tensor categories · arXiv 2306.09745

**Partial Lean results, 2026-12-20.** The conjecture remains open. This directory contains the code underlying the [Left to Solve problem](https://lefttosolve.com/p/arxiv-2306.09745) notes #2921018, #2921021, #2921030 and #2921106. The Lean statement is due to @myonlinecode1988. See [Coulembier, Etingof and Ostrik](https://arxiv.org/abs/2306.09745), particularly Theorems 5.2.1, 5.3.2 and 7.2.2.

## What is missing

The original goal asks for subterminality and the Bezrukavnikov property of every incompressible pretannakian category over an algebraically closed field, with no growth restriction. In [P32.lean](P32.lean#L149) the conclusion of `from_single_test` has exactly the catalogue type. **Its input is unproved.** The catalogue theorem is referenced only for its type. This is a research snapshot, not a solution PR or a registered reduction.

For each incompressible category, let p from X onto S be an epimorphism to a simple object, killing every proper subobject of X. Assume X is not isomorphic to the unit and the kernel is a finite sum of units, possibly zero. It suffices to show that some nonzero map into X vanishes in some positive symmetric degree. This means every map out of the corresponding tensor power invariant under the permutation action kills the tensor power of the given map. [P33.lean](P33.lean) proves that one may test the identity of X when p is an isomorphism and otherwise look for a single nonzero map from the tensor unit into X killed by p that vanishes in some positive symmetric degree. The equivalence concerns tests over the whole category. No converse from the catalogue goal to these tests is claimed.

## Where to start

* [P2](P2.lean) contains `SharedLevel.three_proved` for H1, H2, H4 and the growth test on simples. The H3 in this namespace remains open. The older numbering in [QuotientsProgress](QuotientsProgress.lean) is separate.
* [P3](P3.lean) gives the one-operation test for monoidal comparison. [P13](P13.lean) and [P14](P14.lean) prove subterminality and incompressibility from maximal nilpotence (MN).
* [P20](P20.lean) proves extension across a surjection if the target of that surjection maps to some MN category and the desired recipient is MN.
* [P21](P21.lean) through [P28](P28.lean) construct transfinite diagrams and their limits. `Ascent.quotient` gives a surjection from each moderate-growth category to a moderate-growth incompressible. `Ascent.from_MN` deduces the catalogue conclusion if every incompressible category is MN.
* [P29](P29.lean) and [P30](P30.lean) prove the equivalence between MN and the local tests. [P31](P31.lean) sharpens the earlier H3. [P32](P32.lean) gives a necessary condition for a counterexample, a pairwise comparison criterion under growth, and the exact conditional catalogue result.

## Recheck

Use Lean 4.33.1 with the Left to Solve catalogue module `OMAStatements.S_arxiv_2306_09745` and dependencies on the Lean search path. The check used [formal-conjectures at 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From this directory, in an environment with the pinned Lean toolchain and search path already configured, use the following Bash loop.

```bash
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}."
for m in QuotientsProgress P{2..33}
do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
```

The 24 [axiom reports](axioms.txt) from P32 and P33 list only `propext`, `Classical.choice` and `Quot.sound`. The explicit mathematical hypothesis in the conditional result is a theorem parameter and is not an axiom.

Apache-2.0. Yuta-Sakagami with Codex (GPT-6).
