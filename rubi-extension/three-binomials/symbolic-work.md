# Symbolic-order work rows

For `U=a+b*x²`, `V=c+d*x²`, `N=A+B*x²`, the three work rows have
rational coefficients `N/(U³V^q)` for `q=1,2,3`. On the distinct,
nonconstant locus, let `D=ad−bc`. The exact check keeps all coefficients
and `(g*x)^m` symbolic. It compares the recurrence with independent local
series at both poles: use `V=(dU−D)/b`, `N=(Ab−Ba+BU)/b` at `U=0`;
use `U=(bV+D)/d`, `N=(Ad−Bc+BV)/d` at `V=0`. The constant residuals
cancel. Clearing denominators then verifies each entire decomposition,
not only its terms at the poles. The one-pole terminals apply to these
coefficients on their respective local charts.

For each coefficient at `1/U^j`, multiply it by the primitive for the
single pole at `−a/b` with order `j`; for `1/V^j` use `−c/d`. The
released direct terminal for `U` gives
`x (g*x)^m a^(-j) Hypergeometric2F1[j,(m+1)/2,(m+3)/2,-b*x²/a]/(m+1)`
on its local domain, with the analogous substitution for `V`. The
reciprocal-chart terminal covers the other regular points in the
Toolkit. This does not establish how a held Rubi expression would pick
the reciprocal chart: the slit tests depend on the evaluation point.

## Dispatch boundary

For `Sqrt[x]/(1−x²)` both `x=1/2` and `x=3/2` are regular source
points with the same parameters. The direct Gauss argument `x²` lies
below one only at the first point; the reciprocal argument `1/x²`
lies below one only at the second. Parameter-only tests on the held
integration variable cannot distinguish the two proved domains.

Over the complexes this is not just a poor choice of a cut for one
formula. On a small punctured disk about `x=1`, the principal `Sqrt[x]`
is holomorphic and the coefficient of `1/(x−1)` in the integrand is
`−1/2`. Its integral on a small positively oriented circle is `−π i`.
Consequently no single-valued primitive can be holomorphic at *every*
regular point in that disk. The two proved expressions supply local
primitives; a dispatch claiming that scope needs to represent the chart
or the evaluation point explicitly. The released direct rule is not
replaced.

## Written reciprocal candidate

The existing Rubi extension convention in `4.7.m` writes a local Gauss
condition in the result, not in the `Int` selectors. The same form is
available here; no program or new special-function head is needed to
write the candidate. Use the released direct rule wherever its result is
valid; the candidate is for the remaining reciprocal local domain.

```mathematica
Int[(g_.*x_)^m_.*(a_+b_.*x_^2)^p_,x_Symbol] :=
  With[{j=1+2*p},
    With[{q=-(m+j)/2,z=-a/(b*x^2)},
      ConditionalExpression[
        b^p*(x^j*(g*x)^m*Hypergeometric2F1[-p,q,q+1,z]/(m+j)),
        Not[Element[q,Integers] && LessEqual[q,0]] &&
          (Unequal[Arg[z],0] || Less[Abs[z],1])]]] /;
  FreeQ[{g,m,a,b,p},x] && ILtQ[p,0] && NeQ[b,0]
```

`WeightedReciprocalChart.lean` proves this formula in the original
coefficients, separately for the real and complex Gauss domains, with
`p=−k`. The written `Arg`/`Abs` test excludes the ray `[1,∞)`; for real
arguments this is precisely `z<1`. The occurrence of `(g*x)^m` on both
sides retains its original domain and phase. For example, with
`a=1,b=−1,g=1,m=1/2,p=−1`, the reciprocal formula is valid at `x=3/2`
and off domain at `x=1/2`. Taking `m=1` instead gives `q=0` and a
logarithmic primitive, not the displayed Gauss formula. Setting `b=0`
leaves a regular weighted monomial but removes the reciprocal argument.
The negative-integer pattern is the pole case of the proof; polynomial
terms are left to the existing monomial and expansion rules.

This is a candidate, not another installed downvalue. In particular,
placing a conditional result in a fallback list alone does not prove
that a preceding released downvalue with an off-domain result will
allow the fallback to run.

`check_weighted_release_chart.py` reads rule 39 from the release table
and the candidate above. It verifies the same held match
`(2*x)^(1/2)/(1−x²)` for both probes. The released downvalue has no
argument-domain selector and returns direct Gauss arguments `1/4` and
`9/4`; the candidate returns `4` and `4/9`, and its written condition
accepts only the latter. The test does not alter the released selector
or treat an off-domain result as a failed pattern match. On the real
line the two open components for this example are separated by a pole.
Over the complexes, the residue obstruction above prevents upgrading
pointwise chart selection to a single primitive holomorphic throughout
the punctured disk.
