# Logarithm extension report

The work set has 83 inputs. The traced paths below cover 74 on their stated
local domains. The nine mixed logarithm inputs remain deferred. The counts
refer to checked transformation paths, not a full evaluation of the release
rule engine on the corpus.

| Path | Work inputs | What closes them |
|---|---:|---|
| Aligned weighted logarithms | 55 | The written order recurrences reach the stated quadratic terminals. Bare radical children follow the checked released reductions. |
| Möbius logarithm quotients | 2 | The two-term derivative is recognized before distributing the sum. Both varying rules have no residual; stationary specializations reduce to the affine double pole or a constant. |
| Inverse cube-root log square | 1 | The released rationalizing substitution and affine parts reach a single-log path. The affine zero-pole child uses the first regular released or extension chart. |
| Exponential Möbius logarithms | 16 | Fixed exponential letters reduce the weighted children to released exponential-log and polylogarithm ladders. The unweighted cases end at dilogarithms. |
| Mixed logarithms | 9 deferred | Independent-letter moments at a simple pole remain: a reduction to same-letter or coincident-root cases does not close the general terms. |

The deferred IDs are 51641–51643, 51645, 51681, 51684, 51689, and
51692–51693. The work traces and their limitations are in the
[verification notes](verification.md). [Released precedence](released-overlaps.md)
records the earlier released selectors for the screened overlaps; an
unavailable result chart is not a reason to take an input away from a
productive released rule.

## Domain of the result

Q4 and K have complex local charts only. Positive real witnesses do not
turn the complex dilogarithm or folded logarithm formulas into real
proofs. The real gap is distinct from the closure of the bare radical
children. No projection or new special-function head is used. In the
conditional rules the open condition is written on the result; the
`Int` selectors test only the structural parameters. The joint Lean
coverage results allow a different fixed formula on each regular
neighborhood.

In particular, consider `Log[1+z^2]/(z-1)` on the circle of radius `1/4`
centered at `1`. The source logarithm is regular throughout the closed
disc. Its contour integral around the circle is `2πi Log[2]`, not zero,
so no single-valued function can have that derivative at every point
of the circle. The Lean theorem `log_quadratic_pole_no_primitive_on_circle`
proves this obstruction. Local chart coverage does not assert that the
results glue across such a loop or across a cut of the written source.

## Held-aside replay

One run against the frozen rules at `d074b8772` closed **36 of 40** inputs:
32 aligned quadratic inputs and four weighted exponential logarithms
(52600, 52604–52606). For each closed input, three complex checkpoints
used the same representative coefficients, with derivative comparisons
in both coordinate directions. A chart could change between checkpoints.
Residuals had to close through the checked continuation before the input
counted. No reference antiderivatives were used.

**Not closed:** 51682, 51683, 51685, and 51688. The frozen fragment found
no written match on the tested representatives, so it supplied neither a
result nor a residual path for these inputs. This does not assert that
they lack antiderivatives. No rules were changed after the run; the nine
deferred work inputs remain deferred.

The shared statement checker passes all 240 ledger entries, including
104 logarithm rules. It checks result conditions separately from
selectors and compares the corresponding Lean statements. The local
proof, numerical checkpoint, and released-precedence checks have
separate scopes; none is a full before-and-after release-engine replay.
