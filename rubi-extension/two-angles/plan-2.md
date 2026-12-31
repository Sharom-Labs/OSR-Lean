# Part 2 proposal: two circular angles with different slopes

This is the original proposal. The [terminal audit](harmonics.md) and
[final report](report.md) record the implementation and one-time holdout.
This round implements B0 and the secant/cosecant B1 chart; B2 remains open.

The work examples are from Nasser M. Abbasi's [12000.org collection](https://12000.org/). Write
`U = a+b*x` and `V = c+d*x`, with independent affine parameters. Stationary
angles and `d = ±b` are not new cases. As in Part 1, preserve the original
poles even if a transformation cancels one.

| Numerator × denominator head | Cases | Work IDs |
|---|---:|---|
| `Sin[U]^m Csc[V]^n` | 9 | 74589, 74595–74598, 74602–74605 |
| `Sin[U]^m Sec[V]^n` | 5 | 74664–74666, 74670, 74676 |
| `Cos[U]^m Csc[V]^n` | 8 | 74679–74680, 74685–74687, 74691–74693 |
| `Sin[U]^m Tan[V]^n` | 2 | 74734–74735 |
| `Cos[U]^m Sec[V]^n` | 5 | 74806–74808, 74812, 74819 |
| **Total** | **29** | All circular; all have independent symbolic `b,d` |

## Elementary boundary

- **Known rational slope ratio:** choose a nonzero common slope `ω` and
  relatively prime signed integers `r,s` with `b=r*ω`, `d=s*ω`. With
  `z=Exp[I*ω*x]`, the two angles are Laurent polynomials in `z` after taking
  sine and cosine, and the integer powers/quotients and Jacobian give a
  rational integrand in `z`. This is elementary locally over ℂ. For real
  parameters a real common-angle half-angle chart also gives a rational
  integrand; use the complementary chart at its coordinate pole. The
  rationalized degree can grow with `|r|+|s|` and the orders: early Rubi
  rules should be for small **exact** ratios, not floating approximations
  or unbounded symbolic expansion. A size budget selects a method, not
  the set of elementary instances.
- **No known ratio:** `b/d` is unclassified, not necessarily irrational.
  None of the 29 original expressions has a known rational ratio. A
  rational-ratio rule alone matches **0 of 29** as written, though every
  one has elementary rational-ratio specializations. A purely elementary
  answer in general symbolic `b,d` should not be the goal: nonzero
  harmonics against the remaining poles are generically non-elementary
  at incommensurate slopes. Dropping the poles (or a canceled pole in an
  individual harmonic), a zero-frequency mode, and special cancellations
  are exceptions. Before claiming non-elementarity for a specific case,
  check the logarithmic residues left by reduction at the poles of `V`;
  higher-order poles and cancellations in the sum cannot be decided by
  checking one harmonic in isolation. Do not infer non-elementarity just
  because Rubi returns an inert integral.

## Proposed rule order (complex first)

1. **B0 — finite harmonic expansion.** After released constructive matches,
   match two affine angles with nonzero slopes, `d ≠ ±b`, and a positive
   integer numerator power of `Sin` or `Cos`. Match the other head as a
   positive integer power of `Sec`, `Csc`, or `Tan`, with optional exponent
   1. Expand the numerator into at most `m+1` exponential harmonics and
   dispatch each residual as an exponential times one angular power. The
   zero-frequency residual is an existing one-angle integral. This is one
   finite rule schema, not five lists of problem-specific recurrences. No
   residual has two angular factors, so the expansion cannot reapply.
2. **B1 — use released terminals, add only a missing guarded chart.** Audit
   §4.7.7 #17–18 and #21–24 for secant/cosecant and #11–12 for tangent. For
   positive integral tangent order, expanding its numerator in the remaining
   denominator gives a finite collection of the same pole kernels plus
   elementary exponential terms. The kernel in the coordinate
   `z=Exp[2*I*V]` has a factor `(1-σ*z)^(-N)` (`σ=1` or `-1`) times
   an affine exponential `Exp[μ*x]`. Use the existing `Hypergeometric2F1`
   head in its supported `c=b+1` regime, not an unsupported new special
   function. The proposed direct argument is `σ*z`, with second parameter
   `α=μ/(2*I*d)`; its prefactor is proportional to `Exp[μ*x]/μ`.
   Keep the affine exponential, rather than raising `z` to an untracked
   principal power. Apply only off the cut and with admissible `α`.
   For a regular source point on the direct cut, propose the reciprocal
   chart with argument `σ/z` and parameter `N-α`. Its cut and the direct
   cut meet only at the original pole. Handle nonpositive integral chart
   parameters by rational integration, not division by `μ=0` or an
   out-of-domain Gauss parameter. Release rules that already deliver a
   valid terminal need no duplicate. If the full branch audit shows neither
   chart nor rational fallback is usable as written, leave that instance
   unresolved rather than count it as solved.
3. **B2 — exact commensurate shortcut, if useful.** Before the special-function
   fallback, try a degree-bounded exact `RationalQ[b/d]` rule with existing
   `Subst` and rational integration. Include resonant harmonics where useful;
   do not turn an exact rational ratio into a numerical chart test. This
   yields shorter elementary answers on specializations, not more generic
   work rows. Omit the shortcut from the first patch if stock rational
   substitution already suffices or the results are larger than B0/B1.

The five patterns in the table reduce to two pole signs and a finite numerator
expansion, so a few general rules are plausible **over ℂ**, not 29 new rules.
That is a proposal, not a solve count: count a row only when all its residuals
close with their branch and resonance tests. Test exact commensurate and
incommensurate slopes, both cut charts, a resonant parameter, numerator zeros,
and the original poles; keep released constructive matches first. No new
hyperbolic Part 2 rule is justified by this work set.

**Real export is a later decision.** Pair conjugate modes for real source
parameters and test whether the existing representation can express the real
local primitive without complex-valued intermediates masquerading as real.
If it cannot, propose the real head, semantics, and Rubi spelling for approval
before writing anything for real export. Without that approval, hand in at
most the complex result and report how many real rows remain unresolved.
Part 3 stays out of scope.
