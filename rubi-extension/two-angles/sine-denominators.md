# Same-kind sine denominators: instances and selector witnesses

In the examples take `u = 1`; tuples are `(a,b,c,d,m,n)`.

| Rule | Real matching instance | At `x` | Source and residual derivatives |
|---|---|---|---|
| A2 | `(π,1,0,1,−1,−1)` | `π/2` | `−1`; the factor `cos(π)^−1 = −1` must be retained. |
| A3 | `(π/3,1,0,1,−1,−1)` | `π/2` | `2`; the two residuals contribute `2` and `0`. |

All the real points below that have nonzero denominators have a neighborhood
of such points. The tests compare derivatives, not additive constants.

- **A2 phase test:** with `(π/3,1,0,1,−1,−1)` at `π/2` the source is `2`
  and the written proportional expression is `2` there by accident; at
  `π/6` they are `2` and `8`, respectively.
- **A3 phase test:** the A2 matching example has a regular source at `π/2`
  but A3 divides by `sin(π) = 0`.
- **Equal slopes:** for A2 take `(0,1,0,2,−1,−1)` at `π/4`; the source
  is `√2`, not `2`. For A3 take `(π/3,1,0,2,−1,−1)` at `π/4`;
  the split returns `√2 / sin(7π/12)` instead of `1 / sin(7π/12)`.
- **Integer order in A2:** allowing `m = 1/2` on the principal complex
  branch is unsound. Take `a=π, c=0, b=d=1, n=−1, x=−π/2`.
  The product uses `sqrt(1)=1`; factoring the first power would give
  `sqrt(−1) sqrt(−1)=−1`. The `n` selector scopes this extension to integer
  orders; in Lean it is already implied by the source domain. It is not a
  separate algebraic necessity and has no independent counterexample.
- **Negative integer orders in A3:** in the A3 matching instance, replace
  either exponent by `+1`, retaining `−1` for the other. The source is
  nonzero but the sum is empty (`w=−1`). Replacing either exponent by
  `−1/2` gives `w=1/2`, not a natural binomial order; the written sum
  has no core-v2 value. Zero orders are dispatched separately: if only
  one is zero, the closed algebraic formula need not fail, but there is
  no two-denominator split to do.
- **Free parameters:** `FreeQ` is a matching constraint for the affine
  family, not an extra nonvanishing test. In A2, abandoning constancy
  can also invalidate pulling the multiplier out of an integral: replace
  `m=−1` in the A2 matching instance by an integer-valued function that
  jumps to `−2` at `π/2`. Multiplying a primitive having value `1` there
  by `cos(π)^m` makes it discontinuous. The A3 identity is pointwise and
  does not need every part of `FreeQ` separately for that identity.

These are selector and domain arguments, not Mathematica runs.
