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

At 65 decimal digits, centered differences with step `10^-19` pass 233
comparisons for the 104 rules (mpmath 1.4.1). Every rule is tested in both
complex coordinate directions, with an additional real test for each of
the 25 real statements. Principal log, root, noninteger power,
inverse-angle and dilogarithm domains are checked separately at the
sampled arguments. Complex-only results are not treated as typed real
rules merely because a particular value is real. Twelve further cases exercise a
rejected result condition and a valid alternative at the same regular
source point.

`check_guard_counterexamples.py` verifies 262 counterexamples to written
selectors across Q0–Q4, K, the first-order and affine poles and parts,
all four Möbius rules, and all 57 exponential rules. Each example keeps
the written source regular and violates only its target selector. The
check distinguishes a wrong derivative, a zero divisor or result cut,
and an order step moving away from its terminal. This is separate from
the satisfying witnesses and from the analytic-domain examples in the
notes below. It does not count a shape restriction as an analytic
necessity: for example, `IntegerQ[m]` in Q0 selects the integral-order
family rather than detecting a pole of the formula. In the reciprocal
split, alignment is for the next rule, not the partial-fraction identity.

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

The replay used for the held-aside check can first self-test on the work
corpus with `check_held_aside.py --work-self-test work.json`. It closed
74 work cases at three complex checkpoints under fixed representative
coefficients per input. Its rationalized cube-root path uses the parts
and rational-weight recurrences directly; its other residuals must close
through the checked fragment before a path counts. It takes no stored
answers. This is not a replay of all release downvalues, and an unmatched
input counts as unclosed rather than being assigned a conjectural result.
