# Aligned quadratic rules: Q1 and Q3

Write `Q=f+g x²`, `L=a+b Log[c(d Q)^p]`, `r=k/2`. The source has the written
value `x^m Q^r L`. The renderings match a second quadratic `u+v x²` and test
`u g=v f`; when `g≠0`, the proof parameter is `d=v/g`, and when `f≠0` it
can instead be `d=u/f`. This changes neither the base of the principal
power nor the argument of the logarithm. The real and complex proofs state
the source power guards, the source log guard and (for negative monomial
orders) the pole explicitly. No guard on `b p` is needed.

Q1's decreasing-order side uses `j=m−1`; its increasing-order side uses
`j=m+1`. The Lean premises for `U`, `V` specify the derivatives of the two
residual integrals in the same variable `x`. A log child approaches the
base set `{−1,0,1}` by two; the bare child leaves the log family. Q3 uses
no residual. The `IGtQ` and `ILtQ` selectors implement this orientation;
they are not extra restrictions on the underlying differentiated identity.
Without them the recurrence can run away from the bases (e.g. lower at
`m=−3`, raise at `m=3`), or a nonintegral order never reaches them.

## Worked input: 52503

The input is `x (a+b Log[c (4d+d g x²)^p])/Sqrt[4+g x²]`. Apply Q3 with
`f=4`, `r=−1/2`, `u=4d`, `v=d g`. The coefficient test is `4dg−4dg=0`.
For `g≠0` this gives the terminal result

```
Sqrt[4+g x^2]/g * (a+b*Log[c*(4*d+d*g*x^2)^p] - 2*b*p)
```

No splitting of `Log` is used. Differentiating the root contributes
`x/√Q (L−2bp)`; differentiating the retained log contributes `2bp x/√Q`.
Their sum is the source. The real domain requires `Q>0`, admissible real
power at `d Q`, and positive outer log argument. Over the complexes use
the principal root off its slit and the two stated power/log guards.
At `g=0` the source instead has a constant coefficient and a monomial weight.

## Conditions and witnesses

- All three rules have instances on both domains: take `f=g=a=b=c=d=p=1`,
  `r=−1/2`, `x=1`; choose `m=2`, `m=−2`, or `m=1`, respectively. The
  denominator coefficients are `2`, `−1`, and `1` (Q3 uses `2g(r+1)`).
- Alignment matters: keep `Q=1+x²`, replace `dQ` by `2+x²`, and take
  `b=c=p=1`, `r=−1/2`, `x=1`. The actual log slope is `2/3`, not `1`;
  each boundary term has a nonzero coefficient of the slope error. Free
  parameters matter for the same reason: replacing `a` by `x` adds a
  derivative term that is absent in every result.
- Lowering divisor: `g=0`, or `m=2,r=−3/2,g=1`, makes the written quotient
  undefined even where the source is regular. Raising divisor: `m=−2,f=0`,
  `g=1,x=1` does the same. The raising rule cannot include `x=0`, a pole
  with `m=−2` and a nonzero smooth coefficient. Q3's divisor vanishes at
  `g=0` or `r=−1` with other parameters as in the satisfying instance.
- The power and log domain guards protect written subexpressions. At
  `x=1,Q=−2,d=−1,r=−1/2,c=p=1` the log argument is positive but the radical
  has no real value and jumps across its complex slit. At `Q=2,d=−1,p=1/2`
  the inner power is not real; with `c=−i` the outer log is regular on the
  principal boundary value but the inner power jumps. At `Q=2,d=p=1,c=−1`
  the real log has no value and the varying complex outer log jumps. In
  these examples take `g≠0`, `b=1` and a nonzero log factor on each side.
- The signed order guards protect the direction of the recurrence. With
  `r=−1/2` and `f=g=1`, lowering at `m=−3` emits a logarithmic child at
  `m=−5`; raising at `m=3` emits one at `m=5`. Both move away from the
  terminal orders. Neither is a failure of the parts identity itself.
- The branch guards are pointwise domains for the proofs, not heuristic
  sign decisions on a symbolic integration variable. Constant, erased,
  and resonant cases are routed separately; no inference of nonexistence
  follows from rejection by one selector.

`worked52503_real` and `worked52503_complex` certify the displayed
square-root answer directly. For example, `a=b=c=d=g=p=x=1` gives
`Sqrt[5]*(1+Log[5]-2)` and derivative `(1+Log[5])/Sqrt[5]` at `x=1`.

## Worked reduction: 52475

Here `Q=1-x²`, `S=Sqrt[Q]`, and `L=Log[Q]`. The input is `x³ L/S`.
Q1 with `m=3,r=-1/2,f=1,g=-1` gives `(x² S L-2 U+2 V)/(-3)`,
where Q3 gives `U=-S(L-2)`. For the bare child `V=Int[x³/S,x]`,
the 4.17.3.0 table’s §1.1.2.2 rule 5 matches `m=3,p=-1/2` and returns
`Subst[Int[t/Sqrt[1-t],t],t,x²]/2`. Release §1.1.1.2 rule 12
expands the child as `1/Sqrt[1-t] - Sqrt[1-t]`, so the affine
power rules give `V=S³/3-S`. Substitution and `x²=1-S²` give the closed result

```
S^3*(Log[1-x^2]-2/3)/3 - S*(Log[1-x^2]-2)
```

`WorkedCubic.lean` verifies it on `1-x²>0` over ℝ and on the off-cut
domain of `1-x²` over ℂ. It verifies the same reduction for the symbolic
quadratic and its retained logarithm, not just for integer log exponents.
`WorkOrderCoverage.lean` proves that the Q1 orientations reach one of
`{-1,0,1}` at every integer work order, with its sign and parity deciding
which base. At `r=-1/2` one step divides by `m g` or by `(m+1) f`, neither
of which vanishes in its respective nondegenerate dispatch.

## Worked reciprocal reductions: 52478 and 52482

Keep `Q=1-x²`, `S=Sqrt[Q]`, and `L=Log[Q]`. In 52478 the written
monomial order is `−3`. `RaiseXOrder` gives
`−(S L/x²−H+2B)/2`, with `H=Int[L/(x S),x]` and
`B=Int[1/(x S),x]`. The `H` child matches `ArctanhBaseInward` directly
with `f=1,g=−1,b=p=1`. Its terminal formula is

```
H = -(L-2*Log[S])*ArcTanh[S]
    -PolyLog[2,1-S]-Log[S]*Log[1+S]-PolyLog[2,-S].
```

For the bare child `B`, §1.1.2.2 rule 5 applies with `m=−1,p=−1/2`.
It gives `1/2 Subst[Int[1/(t Sqrt[1-t]),t],t,x²]`. In the child,
§1.1.1.2 rule 40 matches first affine factor `1−t` with exponent
`−1/2`, second factor `t` with exponent `−1`, and denominator of the
first exponent `2`. The new variable is `s=Sqrt[1-t]`; after the
constant multiplier from both substitutions the integral is
`Int[1/(s²−1),s]` evaluated at `s=S`. Released §1.1.2.1 rule 15
therefore gives `B=−ArcTanh[S]`. Inserting `H` and `B` in the Q1
result closes 52478; all its displayed real functions are defined
on `0<|x|<1`. The same formula applies locally over the complexes
where the written arguments are off their cuts.

For 52482 the order is `−2` and the coefficient of the log child
is zero. The sole surviving integral is `Int[1/S,x]`, matched by
released §1.1.2.1 rule 18 at `a=1,b=−1`. This gives the terminal
`−S L/x−2 ArcSin[x]`. These two traces use the original quadratic
and the exact residue exponents; neither needs an extra normalization
of the source logarithm. `worked52482_real` in `RealWorkPrimitiveCoverage.lean`
checks the full real derivative. `worked52482_complex` in `WorkExamples.lean`
checks it independently on the regular complex source, using the bare circular
primitive `ArcSinh[I x]/I` in place of `ArcSin[x]`.

## Work-order check

Run `python3 rubi-extension/logarithms/check_work_orders.py PATH_TO_WORK_JSON`
to check the 55 designated aligned inputs against the written Q1, Q3 and
Q4 patterns. It applies the same reciprocal principal-square-root
normalization to the source and written pattern, without factoring the
quadratic base. Each written match receives the actual logarithmic
residual from the previous step, and the check separately verifies the
expected order along that trace. The run
gave 28 lowering matches, 52 raising matches, and 15 Q3 matches. Terminal
orders were 15 at Q3, 13 at Q4 even, and 11 at Q4 reciprocal. The other
16 end at a bare child: for `m=−2,r=−1/2` the coefficient of the logarithmic
child is zero, so those traces do not use Q4. Each Q4 trace matches exactly
one written terminal for each tested nonzero coefficient-sign combination.
Symbolic coefficients are specialized to `−1` and `1` in these selector
checks; the computed terminal has no residual integral. This does not check
analytic result domains or run the full release dispatcher. No stored answers
or kept-aside inputs are used.
