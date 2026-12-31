# Logarithm rule verification

Run `python3 rubi-extension/logarithms/check_rule_witnesses.py` with
`mpmath` installed. The script reads the **written** patterns, selectors,
and right-hand sides through the common `.m` parser. It supplies a regular
coefficient and evaluation-point witness for every logarithm rule in the
ledger, checks the written selectors, and compares derivatives of the
actual result and integrand on the indicated chart. A residual integral
is sampled with nonzero initial value and midpoint quadrature over the
small differentiation interval. The numerical derivative check is not a
replacement for its translated Lean proof.

At 65 decimal digits, centered differences with step `10^-19` pass 124
comparisons for the 45 rules (mpmath 1.4.1). Every rule is tested in both
complex coordinate directions, with an additional real test for each of
the 34 real statements. Principal log, root, noninteger power,
inverse-angle and dilogarithm domains are checked separately at the
sampled arguments. Complex-only results are not treated as typed real
rules merely because a particular value is real.

The condition counterexamples, dispatch measures, and worked problems
are in [Q1 and Q3](first-rules.md), [Q0, Q2, Q4 and K](quadratic-rules.md),
[M](mobius-rules.md), [C](cube-root-rules.md), and [E](exponential-rules.md).
The work-trace and [released precedence](released-overlaps.md) checks are
separate: the per-rule witnesses neither model release dispatch nor read
any corpus.

`check_work_orders.py work.json` also follows the bare radical children of
Q1. It matches and compares the selected rows of both released-rule tables:
the quadratic order steps, square substitution, affine power and reduction
rules, and inverse-angle terminals. For the affine expansion it checks the
finite binomial expansion in the surviving affine base, and for the sign
selectors it tests representatives of the coefficient signs. This reaches
no residual `Int` on those bare branches. It does not emulate the general
`ExpandIntegrand` utility or establish exact downvalue precedence outside
these paths.
