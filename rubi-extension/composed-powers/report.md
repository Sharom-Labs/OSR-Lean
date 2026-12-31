# Composed binomial powers: local rules in §9.3

The inventory and target domains are in [the plan](plan.md). §1.1.5.2
is the corpus label; Rubi's §9.3 is the home of the existing power-variable
and derivative-divides substitutions. The new definitions belong in the
fallback order immediately before the final §9.3 `CannotIntegrate` rule,
not ahead of the productive released downvalues. This placement is an
ordering requirement, not a claim about the order obtained by loading an
extra file of downvalues. When a released rule already changes coordinates,
try the extension on its unfinished child rather than replacing the
successful part of the derivation.

## Aligned substitution and pole letters

S and S1 are chain-rule transfers to the displayed child. The quotient
scale has derivative zero on its local domain, not one constant value
across all components. The positive-integer S variant instead uses the
polynomial Jacobian so that it also applies at the regular origin. The
inner-power identity raises the chosen value to an integer power; it does
not replace `Sqrt[x^2]` by `x`. P's direct and reciprocal letters are
ordered alternatives: try the reciprocal when the direct argument is
excluded. The two guards cover the regular punctured pole domain. Neither
letter makes a statement about joining primitives across excluded points.

The rational coefficient of the S1 child belongs with affine
normalization and rational or pole continuations, rather than another
composed-power substitution. A real irreducible pole with symbolic
outer order is still a gap. For a strictly half-integer outer order a
regular square-root chart can instead yield a rational child.

The restricted matcher read all 325 solved sources and eight possible
linearity children. It checks literal ordered/flat patterns and the
exponent and constant selectors; it does not decide derivative-divides,
all algebraic normalizations, or recursive release success. In this
stage it found 176 bodies matching S, 120 matching S1, and 87 matching
polynomial S (overlapping counts); none matched P. These are not new
solutions of the solved corpus. The selector audit is paired with reading
§9.3 #17–18, #37–38, #52–54, #67 and the linear-binomial terminals:
for example the direct derivative test precedes S1 on 25191 and 25331,
the linear-recipient terminal precedes the extension on 25030–25037,
and integer or half-integer residuals take their released rational
continuations before a new pole chart. The remaining source overlaps are
also subject to the fallback placement, not evidence that any release
selector was necessary or sufficient on every specialization.

## Positive lattice order

S+ expands the translated integer weight once. Each nonzero term uses a
Gauss primitive in the inner base; the prefactor retains the quotient of
the two written powers so no product-power law across cuts is needed.
No child integral remains. A nonzero term with nonpositive integral
Gauss parameter, or a point on the normalized cut, still needs another
rule. A zero coefficient does not evaluate its exceptional Gauss term.

The selector screen normalizes a reciprocal product a second time when
it exposes an integer outer power. With this normalization the 325
sources and their eight possible linearity children match S on 207
bodies, S1 on 142, polynomial S on 87, and S+ on 100 (overlapping counts).
S+ follows S1 when the latter has an exact inner-power coordinate; in
particular these positive lattice hits do not outrank the release's
integer-inner-power continuations on 25317–25328 or 25335–25337.

## Signed quadratic coordinate

Q keeps `y=x/Sqrt[u+r]`, including the sign of `x` across the regular
origin. The two square equations give `u=r+b y²`, `x=y Sqrt[u+r]`, and
`dy/dx=Sqrt[u+r]/(2u)`. These identities are local to the written root
charts. The two quadratics in the residual belong to released §1.1.2.5
and §1.1.2.6; the integer numerator is expanded once as needed. Conic,
monomial-pole and weighted-binomial reductions can be used only when
their own exponents and chart tests apply. QA is the Appell continuation
when that route does not finish; it is not a new elliptic terminal.
The normalized powers stay in the quotient, including when a constant
scale has a complex phase. No projected complex result is used for the
real negative-intercept gap. Points on the Appell cuts remain outside QA.

Neither Q nor QA has a literal overlap in the 325 solved sources or eight
linearity children. In particular the nearby odd orders give an integral
lattice order instead of an even monomial in the signed chart. Reading
the Euler and quadratic-product selectors checks why the new path must
not replace those continuations.

The pattern `x_^m_.` has no match in an integrand without a power of
`x`, because the default of an exponent is 1. Both Q and QA therefore
have a second rule for `m=0`, with the elementary form
`(r+b y²)(c+d r+d b y²)^p/Sqrt[2r+b y²]` of the child. These two also hold
at the origin, and neither needs `b≠0`. `check_unweighted_conic.py`
differentiates them for real and complex parameters.

## Reciprocal square and linear reciprocal

At zero lattice order S2 transfers to a reciprocal of the inner base,
without taking a square root of a square. Its three-term split sends
both affine-pole terms to P or the monomial terminal. The middle term
has the two-quadratic shape of §1.1.2.3 #58; use that rule only where its
own selector applies. The normalized Appell moment is checked separately
on its own local charts.
The extra zero `1+c v=0` belongs only to the split; the unsplit change
of variables still holds there, but does not claim a closed terminal.
L handles a nonintegral monomial order with a linear inner reciprocal.
Both Appell arguments retain their own cuts, and the phase is kept in
the quotient of powers. No terminal introduces a new function head.

The final selector screen found six overlaps for both S2 forms:
25044, 25052, 25060, 25068, 25077, 25214. The first five already have a
linear reciprocal-square continuation; 25214 has an integral outer
order and uses the rational path after the power-variable substitution.
In particular §9.3 #53 takes the literal `u/x` for nonrational `u` before
the new fallbacks; rational `u` stays with the rational continuations.
There was no literal overlap for L, P, Q or QA. The preceding counts for
S, S1, polynomial S and S+ did not change. The release insertion anchor
is after §9.3 #67 and before #68, so the current normalization and
expansion retries (#63 and #64) also come first. A continuation that already closes
there retains precedence. This is a source-level comparison of the
selectors and known solved shapes, not a dispatched integration run.

## Reserved inputs

On the sampled local charts, 13 of 15 inputs closed in both domains:

| Chart | Input IDs |
| --- | --- |
| S1, followed by the rational split and power or pole primitives | 25236, 25237, 25251, 25333, 25346, 25347, 25350, 25357 |
| QA, the two signed-conic Appell moments | 25240, 25241, 25242, 25255, 25256 |

Two did not close:

- **25039:** the written L selector takes `x^m`, not `(e*x)^m`.
  The screen does not introduce a fractional product-power split. It
  found no matching extension for the scaled source as written.
- **25339:** S transfers at lattice order `k=-1`, but `q=-2` has no
  integer reciprocal for S1, S+ requires positive order, and S2 requires
  zero order. The child of S was not closed by a checked terminal here.

The check substituted fixed parameters and used two points per domain,
with centered differences along both coordinate directions in the
complex case. After the first 11 inputs, cancellation in the S1 pole
sum exceeded the numerical error budget on the next input. That input
and the three remaining inputs were checked at 70 decimal digits and
step `10^-17`, without repeating completed inputs or changing any rule.
These are local witnesses, not a claim about all parameter choices or
about full release dispatch. The gaps in the ledger remain open.
