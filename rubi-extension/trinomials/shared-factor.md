# Shared-factor collapse

Let `D=d+e*x^2`, `T=a+b*x^2+c*x^4` and `V=b*e-c*d+c*e*x^2`.
The remainder condition is `a*e^2-b*d*e+c*d^2=0`. Then
`e^2*T=D*V`: the numerator factor `D` raises its residual order to `p+1`.
The pull-out factor is the locally constant quotient of the written source
and residual. Use absolute bases over the reals (signed binomials on an
interval); use principal powers off the new cuts over the complexes. The
local complex theorem `complex_recentered_shared_factor` also normalizes
each binomial by its nonzero center value. This yields a valid residual
near any regular source point, even when an unnormalized binomial lies on
its auxiliary cut. The written principal rule still uses the joint chart.

Work problem 37450 from the [12000.org collection](https://12000.org/) matches
with `a=d^2`, `b=0`, `c=-e^2` in the printed quartic, and with `-e` as the
coefficient of `x^2` in `D`. The order `p=-3/2` becomes `-1/2` in `D`, leaving
`-3/2` in the other factor. For a witness in both domains, take printed
`d=e=1` and `x=1/2`; both new bases are positive. The residual is a
two-binomial integral, not another instance of the quartic rule.

- Without `e!=0`, take `a=d=1`, `b=c=e=0` and `p=1`. The original integrand
  is one, but `V=0` makes the multiplier undefined.
- Without the remainder condition take `a=d=e=c=1`, `b=0`, `p=1`. The ratio
  becomes `(1+x^4)/((1+x^2)*(x^2-1))` on `x>1`, which is not constant.
- The complex definition leaves out the slit cuts of both new bases and
  requires `c!=0` for the second cut to be thin. With `a=b=-1`, `d=e=1`,
  `c=0` and `p=1`, the remainder is zero and the source is regular near
  `x=1`, but `V=-1` lies on the new cut for all `x`. The dropped degree
  instead uses the existing binomial rules.

## Literal positive-complement handoff

When the intercept `b*e-c*d` and slope `c*e` of `V` are both nonnegative,
the real fallback writes `D^(p+1)*V^p` directly. A defined source has
`T!=0`, so the factorization forces `V>0`; `D` then has the same sign as
`T`, even for an integer order on a negative source base.

- Without the remainder guard in this variant take `a=b=2`, `c=d=e=1`,
  and `p=1`. The two binomials both equal `1+x²`; the ratio
  `(2+2*x²+x⁴)/(1+x²)^2` is not constant.
- Without the intercept guard use `a=c=e=1`, `b=-2`, `d=-1`,
  `p=-3/2`, `x=1/2`. Both factors are `x²-1`, so the source is real
  but the ordinary residual powers are not.
- Without the slope guard use `a=c=d=1`, `b=-2`, `e=-1`,
  `p=-3/2`, `x=2`. Both factors are `1-x²`; the same failure occurs.

The `SharedFactorPositiveEvenReal` variant matches the literal
`a+c*x^4` without binding an absent quadratic term. Its overlap is
with the same released §1.2.2.3 rules as the general positive-complement
variant; those rules retain priority. For this literal variant all four
coefficient guards are independently needed:

- Set `a=d=1,c=e=0,p=1` to see the zero complementary factor without
  the slope test `e!=0`.
- Set `a=2,d=1,c=e=-1,p=1` without the remainder test. The source uses
  `2-x^4`, but the two factors multiply to `1-x^4`, so the ratio varies.
- Set `a=1,c=d=e=-1,p=-3/2,x=0` without the intercept test. Both
  factors are negative although the quartic is positive.
- Set `a=d=e=-1,c=1,p=-3/2,x=2` without the complement slope test.
  Both factors are again negative on a regular real source point.

The separate principal-complex rule `SharedBiquadraticFactorComplex`
needs only `e!=0` and the vanishing remainder in addition to `FreeQ`.
The first two coefficient witnesses above also refute dropping either
of those tests over ℂ. If `c=0` under these conditions then `a=0`, so
there is no regular source point for the written power; there is no
need to guard against a constant nonzero complementary factor in
this literal variant. The sample `d=h=1, x=1/2` lies in its joint
principal chart as well as the real chart.

For problem 37450 write the printed positive coefficients as `d,h`,
so the matched coefficient `e` is `-h`. The rule directly emits

```
Int[(d-h*x^2)^(-1/2)*(h^2*d+h^3*x^2)^(-3/2),x]
```

with multiplier `h^3`. The released §1.1.2.3 rule 58 matches that
literal residual with intercepts `d,h^2*d`, slopes `-h,h^3`, and
orders `-1/2,-3/2`. The intercepts are positive and the determinant
is `-2*h^3*d`, so its written Appell fallback yields

```
x/d^2 * AppellF1[1/2,1/2,3/2,3/2,h*x^2/d,-h*x^2/d]
```

`test_trinomial_written_primitives.py` replays each literal shared-factor
variant followed by the released #58 right-hand side on the specialization
`d=h=1` and differentiates the complete result on real and complex samples.
This is a bounded replay with only those two downvalues, not a claim
about which earlier constructive rules Rubi tries first. It does not add
a new Appell rule.

On the real bounded chart with printed `d,e>0` and `e*x²<d`, set
`κ=Sqrt[e/d]` and `u=κ*x`. The residual differential is
`du/(d²*κ*Sqrt[1-u²]*(1+u²)^(3/2))`. A primitive for the original
integrand is

```
(EllipticE[ArcSin[u],-1] + u*Sqrt[1-u²]/Sqrt[1+u²])/(2*d²*κ).
```

`SharedFactorExample.bounded_example` checks the derivative against the
original integrand on the whole bounded chart, including `x=0`. The
elliptic calculation is an independent check, not an additional literal
match or a replacement for the earlier released terminal.

## The other real signs of the two binomials

If `d,e` are nonnegative, the shared factor `D` is positive wherever
`T^p` is defined. Use the same ordinary residual powers even when the
complement changes sign elsewhere: positive scaling from `T` to `V`
retains the order and domain of the latter. For 37476 take `d=e=1` in
the printed source and `|x|<1`. The literal residual is
`Int[(1+x²)^(3/2)*(1-x²)^(1/2),x]` with unit multiplier. The released
§1.1.2.3 rule 58 matches with intercepts `1,1` and slopes `1,-1`, so
its fallback primitive is `x*AppellF1[1/2,-3/2,-1/2,3/2,-x²,x²]`.
For the exterior example 37708 with printed `b=1`, the same split
applies at `x=2`, with complementary base `x²-1`.

If the intercept and slope of `V` are nonpositive, the direct residual
uses `-D` and `-V`. The multiplier is `-(1/e²)^p`, with the minus sign
from the original numerator. For 37716–37719 set printed `b=1`
and `|x|>1`. The result is `-Int[(x²-1)^(p+1)*(x²+1)^p,x]`.
This residual has a negative intercept with fractional order, so rule 58
is not a terminal on this chart. The collapse itself does not claim that
all the remaining two-binomial orders have a written terminal there.

The `e!=0` witness is the constant source `1` with `V=0` as above.
The positive-shared remainder witness is `a=c=d=e=1,b=0,p=1`, also
as above. The sign guards
have these separate witnesses, with `a=c=1,b=-2,p=-3/2`:

| Guard omitted | `d,e,x` | Why the new bases fail |
|---|---|---|
| `d>=0` in the positive-shared variant | `-1,1,0` | Both ordinary factors are `-1`. |
| `e>=0` in the positive-shared variant | `1,-1,2` | Both ordinary factors are `-3`. |
| Nonpositive intercept in the reversed variant | `1,-1,0` | Both reversed factors are `-1`. |
| Nonpositive slope in the reversed variant | `-1,1,2` | Both reversed factors are `-3`. |

In all four cases `T>0` and the remainder vanishes. For failure of the
remainder in the reversed variant, take `a=c=d=1`, `b=0`, `e=-1`,
`p=1`: the two reversed factors are `x²-1` and `x²+1`, but the source
quartic is `1+x⁴`. The quotient is not constant even on `x>1`.

## Reciprocal exterior handoff

For half-integral `p` and `d>=0`, the nonpositive complement gives
`D<0` throughout the real source chart, hence `x!=0`. The reciprocal
substitution `y=1/x` cancels the negative sign of the reversed numerator.
The residual is

```
Int[y^(-4*p-4) * (-e-d*y²)^(p+1) * (-c*e-(b*e-c*d)*y²)^p,y]
```

with multiplier `(1/e²)^p`. This rule precedes the plain reversal.
For printed `b=1` in 37716–37719 the two factors become `1-y²` and
`1+y²`, and `m=-4*p-4` is `2,6,10,14` respectively. The released
weighted two-binomial rule 66 in §1.1.2.4 has nonzero weight and
orders, unit intercepts, and distinct slopes; its Appell arguments
are in `(-1,1)` since `|y|<1`. With `alpha=(m+1)/2` its primitive,
including the substitution, is

```
(1/x)^(m+1)/(m+1) * AppellF1[alpha,-p-1,-p,alpha+1,1/x^2,-1/x^2]
```

This uses an existing Appell rule, not a new symbolic-order terminal.

- Without the half-order guard, take `a=-1,b=0,c=d=1,e=-1`, `p=-1`,
  and `x=0`: the source exists and the reciprocal does not.
- Without `d>=0`, take `a=c=1,b=2,d=e=-1`, `p=-3/2`, and `x=0`.
  Here both original factors are negative and the reciprocal is undefined.
- The zero-slope witness is the constant source `1`, now with `p=1/2`.
  Without the remainder use `a=c=d=1,b=0,e=-1`, `p=-3/2`, at `x=2`.
  The proposed split replaces the quartic `1+x⁴` by `x⁴-1`.
- Without the intercept guard use the reversed-intercept witness above.
  Without the slope guard take `a=-1,b=0,c=d=e=1`, `p=-3/2`, and
  `x=2`: the source exists but the reversed factors are negative.

For positive `D` and a nonpositive complementary intercept, the exterior
variant inverts without negating either factor. The multiplier is now
`-(1/e²)^p`. At printed `b=1` in 37708, rule 66 receives
`y^(-6)*(1+y²)^(3/2)*(1-y²)^(1/2)`, and the combined primitive is

```
(1/x)^(-5)/5 * AppellF1[-5/2,-3/2,-1/2,-3/2,-1/x^2,1/x^2]
```

The first Appell parameter is not an integer and both arguments are
strictly between `-1` and `1` on either exterior interval. The same
`e!=0` counterexample applies here. For the remainder witness take
`a=c=d=e=1,b=0,p=1/2,x=2`; the proposed factorization would use `x⁴-1`
instead of `1+x⁴`. The positive exterior sign and order guards have
these witnesses:

| Guard omitted | `a,b,c,d,e,p,x` | Failure |
|---|---|---|
| `d>=0` | `1,-2,1,-1,1,1/2,0` | Both factors are negative; the reciprocal is undefined. |
| `e>=0` | `-1,0,1,1,-1,1/2,2` | Both reciprocal radicands are negative. |
| Complementary intercept `<=0` | `1,2,1,1,1,1/2,0` | Both factors are positive at zero. |
| `p+1/2` integral | `-1,0,1,1,1,-1,0` | A negative quartic value admits the integral order, but `1/x` is undefined. |

`SharedFactorTerminal.bounded_work_real` and
`SharedFactorTerminal.exterior_work_real` differentiate these Appell
primitives directly against the original source. The bounded theorem
allows either sign of the matched slope and includes the regular origin;
the exterior theorem covers both signs of the numerator and both
intervals. The weighted lemma explicitly allows the negative even
weights used in 37708. Its separate complex counterpart uses principal
arguments and the same registered `AppellF1` head.

### Literal exterior guards

For `a+c*x^4` the literal patterns test `c>0`, the two strict signs of
`e`, the vanishing remainder `a*e²+c*d²=0`, and the half order. On a
regular real source point the quartic is positive, so `|e|*x²>|d|`.
Thus the two reciprocal bases are positive after choosing the sign of
`e`; there is no need to test the sign of `d` separately. The replay
matches these literal rules on 37708 and 37716–37719 and differentiates
the released weighted Appell result after substitution on both exterior
intervals.

- Dropping `c>0`: take `a=d=1,c=-1,e=±1,p=-3/2,x=0`. The source is
  regular but inversion is not.
- Dropping the strict slope sign: take `a=c=1,d=e=0,p=-3/2`. The
  source is zero and the coefficient `1/e²` is undefined.
- Dropping the remainder condition: take `a=c=d=1,e=±1,p=-3/2,x=0`.
  The regular source is not covered by the reciprocal coordinate.
- Dropping the half-order condition: take `a=-1,c=d=1,e=±1,p=-1,x=0`.
  An integral order admits the negative quartic value, but inversion
  is undefined.
- `FreeQ` ensures the remainder and power identities are transported
  under the reciprocal substitution with the same parameters. For
  example, replace `e,d` both by `(1+x²)` times their witness values.
  With the scale held fixed, the two residual powers contribute scale
  to order `2p+1` and the outside coefficient contributes order `-2p`.
  The proposed pullback is therefore `(1+x²)*F(x)`, where `F` is a
  primitive at unit scale. Its derivative has the extra term `2*x*F(x)`,
  which is not identically zero on either exterior interval.
