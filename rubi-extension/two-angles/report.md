# Two-angle Rubi extension: final report

| Scope | Work | Held aside | What the count means |
|---|---:|---:|---|
| Part 1: equal or opposite slopes | 115/115 | 54/54 | In the [Part 1 proof and replay](two-angle-verification.md), normalization, splitting and finite expansion reduce to one-angle paths. Real and complex rules preserve the original source domain. |
| Part 2: different nonzero slopes | 29/29 | 13/14 | Over ℂ, all residuals closed by literal extension or release rules on their audited domains. In the work set this was 17 cosecant, 10 secant and 2 tangent inputs. |
| Part 3: nonproducts | 0/18 | — | Not attempted; outside the two product plans. |
| **Total** | **144/162** | **67/68** | Counts are not unconditional claims on every specialization. |

The Part 2 work set passed 174 derivative checkpoints. The one-time Part 2
holdout ran with the frozen proofs and replay at `ac0d87d90`, without further
rule changes. The 13 closed inputs passed 78 checkpoints: 10 secant and 3
cosecant. The six points per input use two parameter assignments, two real
points and one complex point per assignment. These holdout points stayed
on the released charts; the complementary chart has separate cut
regressions for secant, cosecant and both harmonics of 74589. Part 1 had
690 work checkpoints and 324 holdout checkpoints in its separate run.

**Open holdout case: 74736**, `Cot[c+d*x]*Sin[a+b*x]^2`. The frozen B0 rule
admits only `Sec`, `Csc` and `Tan` for the denominator head, and no audited
release rule selected this different-slope product before B0. The case was
left unresolved, not counted as closed by the existence of released #12
for a different residual form. No rule was tuned to the holdout.

**Conditions still matter.** For Part 2, require the two distinct nonzero
slopes (`d≠±b`), positive integer orders, and a regular source point. The
secant/cosecant release recurrences test order and rate; the terminal uses
the original Gauss chart when valid and the reciprocal one at its regular
cut points if both parameters are admissible. B1 does not replace tangent
binomial, logarithm or inverse-hyperbolic branch checks, or remove source
poles. A nonpositive-integer parameter of a nonzero harmonic is a
rational-ratio specialization: B2 is elementary and remains open. There
is no real Part 2 rule or new special-function head. See the
[terminal conditions, chart coverage and two release reproductions](harmonics.md).
