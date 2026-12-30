# Quadratic pole reduction: first hand-in

The [rule](../1.1.2.6.m) and its separate real and complex statements are in
`OSR/RubiExtension/Chapter01/Section01_01_02/RaiseQuadraticPole.lean`.
It has an entry in `data/rubi-extension.tsv`. The guard is a fallback guard,
not a claim that the input is unsolvable by a released rule. The unweighted
§1.1.2.5 companion uses the same recurrence at `m=0` but matches three
binomials directly, without a pattern for `x^0`. Do not install it ahead of a
successful released dispatch; checking the final insertion point against the
compatibility set remains a separate test. The translation check compares the
explicit guard and does not assert that Mathematica binds every degenerate
algebraic specialization to the optional patterns. In particular, §1.1.2.5 #27–32 can
preempt it for some exponents.

## Step in the original variable

Write `U=a+bx²`, `V=c+dx²`, `W=e+fx²`, `Δ=bc−ad`, `Γ=be−af`, `M=Δ+dU`,
`N=Γ+fU`, `K=−2a(p+1)ΔΓ`. For `F=x^m U^p V^q W^r`, take

```text
B(U) = ((m+1)+2(p+1)) M N − 2a(p+1)(d Γ+f Δ+d f U)
       + 2(U−a)(d(q+1) N+f(r+1) M).
∫ F dx = (b²/K) x^(m+1) U^(p+1) V^(q+1) W^(r+1)
          − (1/K) ∫ B(U) x^m U^(p+1) V^q W^r dx.
```

The selector is `p<−1` and `a b Δ Γ≠0` (an inequality is on a real-valued
order in the complex rule). The analytic conditions are the original source
power domains, including its principal-value cuts; integral shifts preserve
those domains. This is the finite-root Hermite step: multiply the derivative
of the boundary term by `b²`, then take the constant term in `U`. The result is
`F (K+U B(U))`. Expanding the degree-at-most-two polynomial in **`U`** gives
at most three children with exponent `p+1`, `p+2`, or `p+3`; their excess pole
order is strictly smaller and their order at the other roots does not increase.
Equivalently, expand just the weight in `x²`, as in the written
`ExpandIntegrand` residual: the children have the same new `p+1` and
monomial powers `m`, `m+2`, `m+4`. This does not deepen a pole at zero.
The finite-pole measure precedes polynomial degree (which can increase).
Do not expand the shifted binomial as a numerator before counting orders.

A single such recurrence is **not** divisor-free on all regular inputs. At
`x=1`, the following witnesses are real and extend holomorphically to a complex
neighborhood. Each row changes only the indicated test from the default
`m=0,p=−2,q=1/2,r=3; U=1+x²,V=2+x²,W=3+x²`.

| Test omitted | Witness | Obstruction |
|---|---|---|
| `p<−1` | `p=−1` | `K=0`; a simple pole has a different terminal. On `p>−1` the algebraic identity may still hold, but it does not decrease the specified pole measure. |
| `b≠0` | `U=1` | The identity holds but the boundary term is zero and the residual cancels straight back to the source. Pull out the constant instead. |
| `a≠0` | `U=x²` | `K=0` despite a regular source near 1. Absorb `U` into the monomial order before using a pole recurrence. |
| `Δ≠0` | `V=2U` | `K=0`; collect coincident roots and apply the recurrence to the collected order, not to the two factors separately. |
| `Γ≠0` | `W=3U` | Same obstruction in the other binomial. |

The default in the table satisfies the selector. Thus the recurrence does not
need denominators involving sums of the four exponents; its only genuine
parameter singularities are the resonance `p=−1` and cases where its choice of
root or factorization changes. The complex assertion uses the principal chart,
not a formal replacement of a product of roots by a root of the product.

## Worked case 12151

The source is `√(a+bx²)(c+dx²)^3/(e+fx²)^2`. The following is a complete
real chart for `a,b,e>0`, `f<0`, `c,d>0`, with disjoint binomial roots and away
from the original poles; the chart uses no answer from the collection. This
example uses the finite-pole step above and the rational terminal, not an
elliptic head.

1. Use the rule with `U=e+fx²`, `V=a+bx²`, `W=c+dx²`, and orders
   `(m,p,q,r)=(0,−2,1/2,3)`. Now `Δ=fa−eb`, `Γ=fc−ed`, `K=2eΔΓ`. In the
   following formulas `M=Δ+bU`, `N=Γ+dU`. The residual weight is
   `B(U)=−MN+2e(bΓ+dΔ+bdU)+2(U−e)(3bN/2+4dM)`.
   The boundary term is `f² x V^(3/2) W^4/(K U)`; the sole residual is
   `−1/K` times the integral of `B(U)√V W³/U`.
2. Put `s=x/(√V+√a)`. Define `D=1−bs²`, `T=1+bs²`,
   `P=eD²+4af s²`, `Q=cD²+4ad s²`. Then
   `x=2√a s/D`, `√V=√a T/D`, `dx/ds=2√a T/D²`; the residual in `s` is
   the rational function `J(s)=2a T² Q³ B(P/D²)/(D^7 P)`.
3. Here is an explicit finite-sum primitive for the rational term, with
   coefficients specified in the original parameters. Divide `J` into its
   polynomial part `Σ h_j s^j` and proper fraction. For `z=±1/√b` use the
   pole bound `l_z=11`, and for each of the four zeros of `P` use `l_z=1`.
   In this sign chart the four roots are real: take both signs of the
   square roots of the two roots of
   `e b² y²+(4af−2eb)y+e=0`. Set
   `C_(z,j)=(d/ds)^(l_z−j)[(s−z)^l_z J(s)]|_(s=z)/(l_z−j)!`
   for `1≤j≤l_z`, taking removable values there. Then the answer is the
   boundary term from step 1 minus `1/K` times
   `Σ h_j s^(j+1)/(j+1) + Σ_z [C_(z,1) log|s−z| + Σ_(j=2)^l_z C_(z,j)(s−z)^(1−j)/(1−j)]`
   evaluated at the `s` of step 2. Oversized pole bounds just yield zero
   coefficients and do not affect the primitive. No residual integral is left.

The numerical check specializes this chart to `a=b=e=1,c=2,d=3,f=−9/16`,
where the four roots of `P` are `±1/2,±2`. It checks the differentiated
boundary-plus-residual against the source at real and complex points, and
also exercises the recurrence with independent complex coefficients and orders.

## Verification

`check_rubi_agreement.py` checks the written rule with the existing rule
translator against the Lean pattern, explicit guard, result, and residual.
Only reassociation, commutation, and the expansion of subtraction are allowed
in the comparison. The check is not a run of Rubi's dispatcher.
