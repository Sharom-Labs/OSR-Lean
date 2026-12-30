# Two-angle denominator rules: selector witnesses

Take `u=1`, `b=d=1`, and `m=n=−1` unless stated otherwise. A tuple
in the table is `(a,c,x)`. The comparison is of derivatives at a regular
point, not of additive constants. The notation `S,C` means `Sin,Cos`
or `Sinh,Cosh`, and `κ` is respectively `1` or `−1`.

| Bases | A2: real point on the proportional branch | A3: real point on the split branch |
|---|---|---|
| `Sin,Sin` | `(π,0,π/2)`, derivative `−1` | `(π/3,0,π/2)`, derivative `2` |
| `Cos,Cos` | `(π,0,0)`, derivative `−1` | `(π/3,0,0)`, derivative `2` |
| `Sin,Cos` | `(π/2,0,0)`, derivative `1` | `(π/6,0,0)`, derivative `2` |
| `Sinh,Sinh` | `(0,0,1)`, derivative `1/sinh(1)^2` | `(1,0,1)`, derivative `1/(sinh(2)sinh(1))` |
| `Cosh,Cosh` | `(0,0,1)`, derivative `1/cosh(1)^2` | `(1,0,0)`, derivative `1/cosh(1)` |
| `Sinh,Cosh` | Not a Rubi rule: `cosh(a−c)=0` has no real solution. The complex proportional chart is proved by `AnglePair.proportional_bases`; e.g. `a=iπ/2,c=x=0` has `sinh(a)=i`. | `(1,0,0)`, derivative `1/sinh(1)` |

**A2 determinant:** Set `a−c=π/3` for the circular same-kind cases and
choose `c+x=π/2` for sine or `0` for cosine. The source is `2`, versus
`1/cos(π/3)=2` there by accident. At `c+x=π/6` for sine, or `−π/6`
for cosine, the source is `2`, versus `8` for sine or `8/3` for cosine
(the cosine source at `−π/6` is `4/3`). For the mixed circular case use
`a=π/6,c=x=0`: the source is `2` and the proportional proposal gives
`1/sin(π/6)=2`; at `x=π/6` they are `4/3` and `8/3`. For the
hyperbolic same-kind cases choose `a=1,c=0,x=1`: the ratios
`sinh(2)/sinh(1)=2 cosh(1)` and `cosh(2)/cosh(1)` are not `cosh(1)`.

**A3 determinant:** Each A2 example has a regular source and would make
A3 divide by zero. For the complex mixed-hyperbolic branch use the
complex point in the table. No real example can violate its determinant
condition; `cosh` is strictly positive on ℝ.

**Slope:** In the real A2 examples replace `d` by `2` and choose a small
nonzero perturbation of `x` if needed. At `x` the written result still
uses `c+b*x` where the source uses `c+d*x`. These different arguments
have different values on some regular point in every sufficiently small
interval, since neither `S` nor `C` is locally constant. The same change
invalidates A3: its entire right side is the identity for `d=b`, so it
returns that different source. For numerical instances of both see
[the sine witnesses](sine-denominators.md#same-kind-sine-denominators-instances-and-selector-witnesses).

**Orders:** In any A3 real example replace one order by `+1`. The source
is nonzero and `w=−1` gives an empty sum. An order `−1/2` gives `w=1/2`
and the finite-binomial reading is undefined. Zero does not require a
split. For A2 the principal-power counterexample for `Sin,Sin` is in the
[sine witnesses](sine-denominators.md#same-kind-sine-denominators-instances-and-selector-witnesses).
For `Cos,Cos` use `a=π,c=x=0,m=1/2,n=−1` with a negative retained base
instead (`x=π`): the source is `−1` but extraction gives `+1`.
For `Sin,Cos` use `a=−π/2,c=0,x=π,m=1/2,n=−1` for the same sign
failure. In the proportional hyperbolic same-kind cases the coefficient
can also be `−1` over ℂ: translate the first angle by `iπ`, and choose
the retained value to be `−1` (e.g. `asinh(−1)` for sinh and `iπ` for
cosh). Integer selectors scope the written rules to Part 1; the second
A2 order need not independently be integral in every smaller subcase.

**Free variables:** `FreeQ` fixes the affine parameters and orders. In
A3 the finite-sum identity itself is pointwise; there is no independent
counterexample for each `FreeQ` argument. In A2 a changing order can
make extraction invalid: at a point with coefficient `−1`, a jump from
order `−1` to `−2` makes the factor jump even for a residual primitive
chosen nonzero at the point. These are domain and selector arguments,
not Mathematica runs.

## A4 numerator expansion

For all four orientations and both families use `a=1/3,c=0,b=d=1`,
`p=2,m=−1`, `x=1/3`, and `u=1`. The retained base `B(x)` is nonzero
and the derivative is `H(2/3)^2/B(1/3)`, where `H` is the numerator head.
The sum is just the square of the two terms in its addition formula.

- Dropping equal slopes and taking `d=2` changes the source derivative
  to `H(2/3)^2/B(2/3)` without changing the sum. The two values differ
  for each choice of `B` at this point.
- Replacing `p=2` by `p=−1` leaves a nonzero source but an empty sum.
  Replacing it by `p=1/2` is outside the finite-binomial reading.
- `a≠c` and `m<0` are progression guards: with `a=c` the expansion
  collapses back to the input (for example `Sin[x]^2/Cos[x]`). With no
  negative order, an expanded positive power could be selected as the
  new anchor for a remaining positive power at the old angle. The
  identity alone does not need these guards; already one-angle powers
  and two-angle polynomials use the existing terminal routes instead.
- `FreeQ` is an affine matching guard. The pointwise finite-binomial
  identity needs no counterexample for separately varying each parameter;
  the reduction is applied only to constant phase differences and orders.
