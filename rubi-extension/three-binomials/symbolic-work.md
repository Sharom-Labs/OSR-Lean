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
