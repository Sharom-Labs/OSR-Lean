# Symbolic orders

For 37918–37919 set `r²=-c/a`, `b=-e/d`, and `z=r*x²`. The
quartic is `a*(1-z)*(1+z)`. For a single pole let `F_k` and `G_k`
be the released §1.1.2.3 Appell expression with second argument `z`
and `-z`, respectively, and parameters `(1/2,-q,k,3/2)`. Then the
normalized primitives are

```
S = (F_1 + G_1 + F_2 + G_2)/4
T = 3*S/4 + (F_3 + G_3)/8
```

Multiply `S` by `d^q/a²` for 37918, and `T` by `d^q/a³` for
37919. The coefficients come from partial fractions in `z`; they do
not require expanding the symbolic power of `d+e*x²`.
`SymbolicBinomialOrder.real_work_original` and
`SymbolicBinomialOrder.complex_work_original` verify these primitives
against the original integrands on their respective centered charts.
For example take `a=d=e=1`, `c=-1`, `r=1`, `x=1/2` with arbitrary `q`.
The real result requires a real `r`; a complex conjugate pair is not a
real terminal. The separate principal complex proof uses the two slit
conditions, not a real part. Both proofs permit `x=0`.

The unweighted literal factor rule matches `a+c*x^4` without
requiring a missing `x²` term to match an optional coefficient. It
precedes the absolute-value factor split and emits three quadratic
binomials. Released §1.1.2.5 rule 39 tries `ExpandIntegrand` on that
product; the quadratic-pole recurrence also gives the displayed
coefficients while keeping `(d+e*x²)^q` unchanged. The written weighted
recurrence has a monomial pattern, so its matching an absent weight is
not assumed. The above proofs verify the resulting expressions, not
that the released matcher selects this sequence.

The other four symbolic-order work rows remain open as full Rubi
rules: 38703, 38705, and 38706 can use the receiving weighted rational
solver where its written direct chart applies, but no chart-selection
claim is made for the reciprocal or unsplit cases. Row 39029 also has
symbolic `q`; the weight resonance, unsplit real locus, and exterior
chart are not covered by the centered Appell handoff.

For the integer factor rule itself, each guard has a witness with all
other guards true (set the binomial power to zero):

- With `a=1,b=c=0,p=-2`, removing `c!=0` would replace a constant
  integrand by an inverse power of a zero factor.
- With `a=c=1,b=0,p=-2`, removing the discriminant guard would
  call for `Sqrt[-4]` in the real rule. The source is positive.
- With `a=1,b=0,c=-1,p=1/2,x=1/2`, removing the integer test
  would take real square roots of a negative factor and a negative scale.

The positive-discriminant example above also applies directly to the
written split at `p=-2` and `p=-3`: the factors are `2-2*x²` and
`-2-2*x²`, and their full powers and the multiplier `(-4)^(-p)`
reduce to the normalized partial fractions above.

The numerical check reconstructs both partial fractions by repeatedly
raising one of the two negative orders, checks the resulting coefficients
exactly, and differentiates the resulting Appell sums on real and
principal-complex samples, including `x=0`.
