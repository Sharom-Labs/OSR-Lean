# Ordered exterior third-kind chart

For `U=a+b*x²`, `V=c+d*x²`, `W=e+f*x²`, write
`D=af−be`, `T=bc−ad`, `G=cf−de`. The `ThreeBinomialOrderedPole` rule handles
`x²/(√U√V√W)` over ℝ on its regular domain when `e<0`, `b≠0`, `D>0`, and
`T>0`. For three negative intercepts and positive slopes, label the roots
in `x²` so that the root of `V` is least and the root of `W` greatest.
Then both differences are positive. `negative_intercepts_ordered_pole_binding`
proves the existence of that binding for distinct roots on the regular real
domain. The rule follows the released rules
and the exterior chart that can use a positive intercept.

Put `L=T/G`, `w=√L√W/√U`, `k=a/(eL)` and `n=b/(fL)`. The relation
`GU=TW+DV` implies `G>0` on the source domain. It also gives the first of
the three chart factors; the others are obtained by cross multiplication:

```text
1−w²   = (D/G)(V/U)
1−k w² = (D/(−e))(x²/U)
1−n w² = D/(fU)
```

All three are positive where the source is real and regular. In particular,
there is no additional parameter test on `G`, `L` or `f`. Let `φ=ArcSin[w]`
and `S=√(−e T)`. On either real component, `F(φ|k)` differentiates to
`(x/|x|) S/(√U√V√W)`, and `Π(n;φ|k)` has the additional factor `fU/D`.
Hence the moment is

```text
(x/Sqrt[x²]) * ((D/f) EllipticPi[n,φ,k] − a EllipticF[φ,k]) / (b S).
```

The terminal has no residual. The check uses `x²−2,x²−1,x²−4` on both
real components. For the guard witnesses below, each real source is regular
at `x=2.1`, the other three numerical guards hold, and the formula fails:

| Guard removed | Factors | Failure |
|---|---|---|
| `e<0` | `1+x²,2+x²,x²` | `e=0` in the parameter and scale |
| `b≠0` | `1,5−x²,x²−1` | zero divisor `b` |
| `D>0` | `x²−4,x²−1,x²−4` | `w²=1` and `k=1`; a singular elliptic kernel |
| `T>0` | `x²−2,x²−2,x²−4` | `L=0` |

Replacing `b` by `x` in `−5+bx²,x²−1,x²−9` preserves the numerical guards
near `x=4`, but letting that parameter vary changes the derivative.
This chart does not extend to the general complex principal domain:
`−2−x²,−5−2x²,−1−x²` are positive at `x=2i` and satisfy the four parameter
guards, but `Sqrt[x²]` is on its cut. No real part or additional special
function is required for the real proof.
