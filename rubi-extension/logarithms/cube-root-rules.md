# C: the inverse cube-root logarithm square

Rule numbers below give the 4.17.3.0 release table first, with the
converted table in parentheses when they differ. For 52334,
§3.4 rule 9 (6) matches monomial order `2`, base exponent `−1/3`, and
log order `2`. Its logarithm power selector accepts order `2`
even though `(2+1)/(-1/3)=-9` is negative. It gives `-3 Subst[Int[y^(-10)*L^2,y],y,x^(-1/3)]`,
where `Q=d+e*y`, `L=a+b*Log[c*Q^p]`, and `p` is the power denoted
`n` in this work input. This uses the written source branch.

On the rationalized integral, §3.3 rule 10 matches affine weight
`y^(-10)` (intercept `0`, slope `1`), log order `2`, and gives the
primitive `L^2/(3*y^9)−2*b*p*e/3*Int[y^(-9)*L/Q,y]` after multiplication
by `−3`. It does not split the original log.

`check_mobius_cube_work.py PATH_TO_WORK_JSON` checks the first substitution
and the parts rule against both rule tables, including the generated
exponents. It traces the generated weights through the two released
`ExpandIntegrand` sites, verifying the partial-fraction coefficients by
clearing denominators. It checks both pole paths at representative
positive and negative slope ratios, and that an absent intercept cannot
enter the extension. This is a trace of the indicated rules, not a
replay of general Rubi dispatch.

## Released steps for the rational weights

The residual matches §3.3 rule 30 (57): `RFx=y^(-9)/Q` and log exponent
`1`. Its `ExpandIntegrand` dispatches the following literal children,
with constant multipliers and addition handled by released linearity:

```
Int[y^(-9)*L/Q,y] = Sum[(-e)^j/d^(j+1)*J_(j-9),{j,0,8}]
                  + (-e)^9/d^9*I_0
```

Here `J_m=Int[y^m*L,y]` and `I_0=Int[L/Q,y]`. For `I_0`, §3.3
rule 2 takes the matching logarithm and weight base `Q` and order
`−1`; substitution `t=Q` leaves `Int[(a+b*Log[c*t^p])/t,t]/e`.
The released §3.1.2 rule 1 gives `I_0=L^2/(2*b*p*e)`.

For `m=−9,…,−2`, §3.3 rule 7 matches `J_m` and gives
`(y^(m+1)*L−b*p*e*R_(m+1))/(m+1)`, where `R_j=Int[y^j/Q,y]`.
At `j=−8,…,−2`, §1.1.1.2 rule 22 (13) takes `Q` as its mandatory
first affine factor, with order `−1`, and `y` as its optional-constant
second affine factor, with order `j`. `ExpandIntegrand` gives powers
of `y`, a simple pole at zero and a simple pole at `Q=0`. At `j=−1`,
§1.1.1.2 rule 15 (3) splits the two simple poles. The terminal power and
affine reciprocal rules of §1.1.1.1 give, for `j=−k`,

```
R_(-k) = Sum[(-e)^j*y^(j-k+1)/(d^(j+1)*(j-k+1)), {j,0,k-2}]
       + (-e)^(k-1)*Log[y]/d^k + (-e)^k*Log[Q]/(d^k*e).
```

## The remaining simple pole

The release already has a path for `J_−1`: §3.3 rule 6 produces
`L*Log[z]−b*p*e*Int[Log[z]/Q,y]` with `z=-e*y/d`. The child matches
§3.1.3 rule 5 (2) directly: its log scale is `−e/d`, hence its
selector `e + (−e/d)*d == 0` holds. The result is
`L*Log[z]+b*p*PolyLog[2,Q/d]`. This route is left
alone when the direct chart of the released result is available.

When `e/d>0` and `y>0`, the released `Log[z]` has negative argument
and `Q/d>1` is on the dilogarithm cut. The extension matches `J_−1`
with the positive slope ratio and instead returns

```
J_(-1) = (L-b*p*Log[1-z])*Log[y]-b*p*PolyLog[2,z],  z=-e*y/d.
```

This uses only real arguments on the regular real source, and is also
holomorphic on the complex log chart. The proof keeps the original
logarithm intact. The complete primitive on this chart is the first
formula above with each child replaced by these explicit results and
`y=x^(-1/3)`. The displayed finite sums collect repeated rules, not
additional integration steps. `worked52334_real` and
`worked52334_complex` verify the pullback. Released constant or
monomial-log rules handle the degenerate cases where the affine letter
or the logarithmic slope disappears on the written source domain.

## Coverage and released precedence

The released expression `L Log[z]+b p PolyLog[2,1-z]` is proved
separately over ℝ and ℂ in `released_affine_log_at_zero_real` and
`released_affine_log_at_zero_complex`. For example, with `d=1,e=-2`,
`p=2`, `c=1`, and `y=1`, the source base is `-1` but its square is
positive. Here `z=2` and the released result is regular; the extension
must not replace it with a direct dilogarithm at `2`.

The two `inverse_cube_root_log_square_cover_*` proofs take this
released chart first whenever `Log[z]` is regular. Otherwise they use
the direct dilogarithm: in the complex proof the inverse principal cube
root is in the right half-plane, and a `z` on the log slit is off the
dilogarithm slit. The stationary and monomial affine-letter cases
terminate without a dilogarithm. In the rationalized variable, when
`L'=β₀/y` their primitive is
`(L^2+2*β₀*L/9+2*β₀^2/81)/(3*y^9)`, with `β₀=0` for a stationary log.

The separate `inverse_cube_root_stationary_*` proofs cover `b=0`, `p=0`
or `e=0` directly by `x³ L²/3`. In these cases `L` is the written constant
coefficient, so the released monomial rule applies without cube-root
substitution. For example, `a=b=d=e=1`, `p=0`, `c=-2`, and `x=1` gives a
constant complex log argument on the cut. The primitive retains its
principal value without claiming a derivative of the log on that cut.
This is a constant-value identity, not a change to the written domain of
the unsimplified input.

The positive-real-ratio rule remains the real fallback. The complex
`AffineLogAtZeroDirectChart` result additionally covers a regular inverse
cube-root coordinate with arbitrary nonzero complex slope and intercept.
It keeps `Log[y]` and `PolyLog[2,z]` in the result, whose condition tests
`y` and `1-z` against the log cut. The released `Log[z]` chart stays first
where regular, and `affine_at_zero_conditional_chart_cover` verifies the two
conditions jointly. For instance, take `d=1`, `y=1+I/2` and
`e=2/y`. Then `z=-2` rejects the released logarithm but the direct result
is regular. No test of a running `y` is used as an `Int` selector.

The written pole pattern requires a literal affine intercept `d_`, not an
optional zero intercept. This leaves monomial logs such as `Log[c*x^n]/x`
with the released monomial-log rules and never tries the new ratio `e/d`
when the intercept is absent.

## Conditions and witnesses

- Take `a=b=c=d=e=p=y=1` for both proofs. Here `z=-1` and the
  release's auxiliary arguments are `-1` (log) and `2` (dilogarithm).
- The ratio guard excludes the other chart: take `d=1,e=-2,y=1`,
  `p=2` and `c=1`. The original powered log is defined over ℝ, but the
  extension would use `PolyLog[2,2]`. Taking `d=0` also makes the
  proposed `z` undefined, although the original log can be regular.
- With the witness constants except `a=y`, at `y=2` the candidate
  acquires the extra term `Log[y]` from the variable coefficient.
- At `y=0` the input pole is undefined. At `y=-1,d=3,e=1` with
  the other witness parameters, the source's affine power is regular
  but the output `Log[y]` is not on its real or holomorphic chart.
- An independent real failure of the power condition uses
  `d=e=-1,y=1,p=1/2`. In the complex case use the same point and
  `c=-I` to put the outer log off its cut while the power base is on
  its own. With `d=e=y=p=1,c=-1`, the power base is positive but
  the outer log is on the cut.
