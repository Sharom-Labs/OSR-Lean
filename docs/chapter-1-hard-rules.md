# Chapter 1 hard rules

## Scope at 542c2f1e

The `hard` entries from the chapter 1 draft inventory match the following
open original rules after resolving their current names. Counts are per domain;
the three high-degree identities occur in both columns. The two arbitrary
polynomial rewrites belong to the any-polynomial lane, not this branch.

| Argument needed | Real | Complex |
| --- | ---: | ---: |
| Real elliptic form or a proof the original result is undefined | 9 | 0 |
| Hypergeometric domain and branch checks | 0 | 13 |
| Elliptic domain and branch checks | 0 | 29 |
| Derivative identity modulo two parameter equations | 3 | 3 |
| Arbitrary polynomial rewrites (out of scope) | 0 | 2 |

For complex rules, check both the head domain and the cuts of the expressions
feeding the head. `Hypergeometric2F1Domain` accepts either `c = b + 1` or
`c = a + 1`. In the first case it rejects a nonpositive integer `b` and
requires `1 - z` off the slit unless `a` terminates the series; the second
case swaps `a` and `b`. Elliptic F and E require `1 - m sin² φ` off the slit;
Pi also needs `1 - n sin² φ` off the slit. F and Pi have additional amplitude
strip restrictions at the exceptional parameters in their head definitions.
Those are tests to pull back through each rule; they are not conditions to
append indiscriminately to all rules.

## Exterior quartic: rules 25 and 26 of section 1.1.3.1

Both originals have `a < 0`, `b > 0` and integrand `1/√(a + b x⁴)`. Rule 25
also requires `√(-ab)` to be an integer. Put `k = √(-ab)` and `q = (-a/b)^(1/4)`.
The integrand exists exactly where `|x| > q`. There the printed arcsine
argument has square `2 k x²/(a + k x²) > 2`: at `a = -1`, `b = 1`, `x = 2`
it is `8/3`, whereas the integrand is defined. The original therefore needs
a refutation, not a vacuous real proof.

The replacement `-F(arcsin(q/x) | -1)/(q√b)` needs no additional condition
on either exterior component. A 45-digit numerical differentiation check
at `x/q = -2, 1.1, 3` for `(a,b) = (-1,1), (-4,1), (-2,3)` gave absolute
errors below `2e-46`; the first two parameter pairs meet rule 25's integer
condition as well. The printed arcsine square ranged from `2.25` to `11.53`.
`OSR/Toolkit/EllipticReciprocalQuartic.lean` proves the common derivative and
arcsine bound. The two rule-level refutations are proved at the witness above. Each `RealForm` variant retains the original conditions and has a proved instance at the same witness.
