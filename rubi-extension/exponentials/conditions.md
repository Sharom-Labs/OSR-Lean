# Written-domain and parameter witnesses

The derivative checks use the written primitive, not reference answers.
A guard that protects an existing rule's priority is distinguished from a
hypothesis needed for the derivative identity.

| Condition or choice | Witness or failure without it |
|---|---|
| Affine exponent | For `ex=x^2`, `F=2`, the weight has slope `2*x*Log[2]`, not `Coeff[ex,x,1]*Log[2]`. The same constant-slope primitive does not differentiate back. |
| Independent parameters | If the coefficient `f` of a sine power is replaced by `x`, the supposedly constant quotient of the scaled and normalized angle powers has nonzero derivative. A varying angle slope likewise adds a term to the derivative of the angle. |
| Nonzero base and slope | `F=0` has no logarithm, and `e=0` makes the coordinate derivative zero. The latter case reduces to the integral of an exponential times a constant. A negative constant `F` is tested over ℂ and is not excluded there. |
| Two nonzero modes | In the hyperbolic orientation with `A=(g+f)/2`, take `g=-f!=0` to make `A` vanish. If only `B` vanishes, the Gauss primitive can still have a meaning, but a released elementary rule already handles the one-mode density. The elementary rate-one formula actually divides by `z` and needs `B!=0`. The circular analogues are `g=±I*f`. |
| Elementary slope condition | Holding the expression fixed and changing the exponential rate changes the derivative of `W/(z(1-z)^n)` times the source angle power. It is constant only at the rate used in that rule. For `n=-1`, the stated result divides by `n+1`; the applicable Gauss rule has no such division. |
| Equal and distinct orders | Changing just one order in a cancellation rule leaves a nonconstant residual, e.g. `Sin[u]*Csc[u]^2` leaves `Csc[u]`. At unequal orders the doubled-angle terminal cannot use a single power of the same order on both roots. Appell at equal orders is mathematically possible; the unequal-order selector gives precedence to the one-binomial terminal. Likewise the nonzero-order selector keeps Appell from taking over a lone power. |
| Finite nonzero parameter | `β=0` makes the written primitive divide by zero. At `β=-1` a nonterminating Gauss/Appell expression has denominator parameter zero. An admitted reflected case takes `β_+=0` and `β_-=-1/2` for total order `1/2`. Positive integral orders, and single-power cases already completed by Rubi, are left to released rules. |
| Source and quotient powers | A written reciprocal still has a pole even if formal multiplication would cancel it. At a zero of `1-z` an integer positive power can be regular in the source, but the corresponding quotient as written is undefined. For nonterminating Gauss/Appell, a normalized argument on `[1,∞)` is excluded by the head's domain even if the source is regular. Testing in the open domain does not establish continuation at the boundary. |
| Real orientation | For the hyperbolic sum `g=1,f=-3`, the positive chart has a negative factored coefficient and the negative chart a positive one. The positive chart is preferred when the two charts are otherwise equally applicable. The rule looks only at the parameters, not at which side of a zero `x` lies. |

The sample sets include both angle families, both orientations, both choices
of fixed reciprocal Appell order, and real hyperbolic cases with positive
and negative angle. `check_normalization.py` differentiates the written
quotients and checks the shapes of the released continuations. The exact
simultaneous parameter-pole locus is also proved in `ParameterCoverage.lean`:
for total order `m` and scaled slope `gamma`, it is `m=j+k` and
`2*gamma=j-k` for nonnegative integers `j,k`. This is only parameter
coverage; it does not turn an undefined written result into a value.

`check_written_rules.py` reads each of the 102 `.m` rules and checks a
parameter assignment that satisfies its written selectors and rejects earlier
rules with the same pattern. It differentiates the parsed right side and
compares the result to the parsed left-side density off the cuts. In a
reduction, it varies the arbitrary local value of each residual primitive
while supplying its prescribed derivative. These are rule-level witnesses,
not a Rubi dispatch or corpus test.
