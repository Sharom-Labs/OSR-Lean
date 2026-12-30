# The first `Int` step for two affine angles

The four additional downvalues take two powers with a constant multiplier
(default 1). `F_` and `G_` bind **head symbols**, not calls to a simplifier. Each
must belong to the corresponding six-element list. In the equal-slope rule
at least one must be a quotient or reciprocal. The opposite-slope rule
reflects the second phase and normalizes both heads in a single step. The
integer table is the same for circular and hyperbolic heads:

| Head | Sine order | Cosine order |
|---|---:|---:|
| `Sin` / `Sinh` | m | 0 |
| `Cos` / `Cosh` | 0 | m |
| `Tan` / `Tanh` | m | −m |
| `Cot` / `Coth` | −m | m |
| `Sec` / `Sech` | 0 | −m |
| `Csc` / `Csch` | −m | 0 |

With `d = -b`, write `c+d*x = -(-c+b*x)`. A sine power of order `r` contributes
`(-1)^r`; the cosine contributes no sign. The proof uses the domain of the
**original** heads and powers. A canceled pole does not become a valid point
of the source. All selectors use literal affine patterns, not `Coefficient`
or a procedure that fabricates a match. Powers written without `^1` bind the
optional exponent to 1, including the A2/A3/A4 rules that consume the residuals.

## Placement and termination

Try existing constructive rules first. Place the two-angle rules before
returning an inert integral, with A2/A3 ahead of A4 and the broad head patterns
after the literal sine/cosine ones. One normalization step sends the pair
`(opposite slope?, number of reciprocal/quotient heads)` to `(0,0)` in
lexicographic order. A second such step cannot match that canonical product.
A2 eliminates a denominator base; A3 removes at least one pole angle in every
residual of the finite split. A4 moves a positive factor to the surviving pole
angle. A term with no poles goes to the released positive-power reduction;
one with just one angle goes to the released one-angle rules.

The competing release rules do not furnish an inverse two-angle step:

- **§4.7.3 #7–8** put sine/cosine powers into cosecant/secant form, but only for
  a **noninteger** order. **#1–2** require a reciprocal already present at that
  same angle. **#13–14, #19–20, #21–22** require additive polynomial factors,
  not a product of monomial powers at two phases.
- **§4.1.5 #15–16, #31–32** introduce cotangent/tangent from a power of a
  **sum** of sine and cosine terms or its reciprocal. In #15–16 both summands
  are structured patterns; the optional multipliers default to **1**, not
  zero. A bare sine or cosine power cannot bind that sum. **§4.1.2.3 #21, #23**
  likewise require additive sine binomials. **§4.1.7 #35–36** and **§4.7.5 #71**
  are fractional/half-integer conversions, not integer inverses.
- **§§4.7.7 #33–35 and 6.7.7 #31–33** can introduce tangent/cotangent heads,
  but their inputs require an exponential weight and a trigonometric or
  hyperbolic binomial. Common-angle substitutions and formulas can introduce
  those heads in an answer, or in a *one-angle or rational* residual; these do
  not recreate a two-angle normalization input. In particular the equal-slope
  rule rejects identical phases. The released positive cosine-power rule
  **§4.7.9 #56** consumes the positive residual in work case **74729**.

A4 uses a numeric `Table` and explicitly returns 1 for an exponent of zero,
so that a vanishing addition coefficient does not give Wolfram's `0^0`.

## Real examples and why the selectors are there

- Equal slopes: `Sec[1+x] Sin[x]` and `Sech[1+x] Sinh[x]`. At `x=1/4`,
  each source equals the sine (or sinh) times the inverse cosine (or cosh).
  If the second slope is changed to 2 and the test is omitted, the rewritten
  denominator still uses slope 1 and its value changes at that point.
- Opposite slopes: `Sec[1-x] Sin[x]` (work case 74741 has symbolic phases) and
  `Cosh[x] Csch[1-x]`. At `x=1/4`, the circular denominator is even;
  the hyperbolic denominator is odd, so its reflection needs the minus sign.
  Changing the reflected slope to −2 while still using `b=1` breaks the
  identity. Reflecting a fractional odd-head power also fails on its
  principal branch: for `Sin[-x]^(1/2)` at `x=-1`, multiplying
  `Sin[x]^(1/2)` by `(-1)^(1/2)` changes the positive square root to its negative.
- The two head-list tests exclude, for instance, a circular/hyperbolic pair
  and a logarithm; the table has no meaning for such matches. `FreeQ` on
  the affine coefficients and multiplier prevents `x`-dependent parameters
  (e.g. `Sec[1+x] Sin[x] Exp[x]` is not a two-angle product times a constant).
  The nonzero slope, unequal-phase, and nonbasic-head tests are dispatch and
  loop guards, not mathematical singularities: at zero slope the result is
  constant times `x`; if the phases agree the release's one-angle path should
  win; without a nonbasic head the equal-slope rewrite would call itself.
