# Worked sum: 86618

The source is `F^(c*(a+b*x))*Sqrt[g*Cosh[d+e*x]+f*Sinh[d+e*x]]`.
Let `u=d+e*x`, `L=g*Cosh[u]+f*Sinh[u]`, `W=F^(c*(a+b*x))` and
`r=b*c*Log[F]`. No expansion in the order is needed: use `n=1/2`.

The two modes are `A*Exp[u]+B*Exp[-u]`, with `A=(g+f)/2` and
`B=(g-f)/2`. If the first rule applies, `q=-(B/A)*Exp[-2*u]`,
`rho=-2*e`, and `beta=(r+e/2)/rho`. On the domain of the written
result the antiderivative is

```text
     Sqrt[L]          W Exp[u/2]
------------------  * ---------- * Hypergeometric2F1[-1/2,beta,1+beta,q].
Exp[u/2] Sqrt[1-q]    rho beta
```

For the second rule replace `(u,e,A,B)` by `(-u,-e,B,A)` in the
formula (keep `W`, `L` and `r`). Rule selection uses only the parameters.
The product `Exp[u/2] Sqrt[1-q]` is the normalized angle factor; its
quotient with `Sqrt[L]` is locally constant. Indeed `L=A Exp[u](1-q)`
and both sides of the quotient have logarithmic derivative
`(e-q'/(1-q))/2`. This argument does not identify the quotient with a
square root of `A` on a complex cut.

The normalized exponential `Y=W Exp[u/2]` satisfies `Y'=rho beta Y`
and `q'=rho q`; hence the Gauss differential identity gives exactly
`Y Sqrt[1-q]` as the derivative of the normalized primitive. Multiplying
by the locally constant quotient gives `W Sqrt[L]`, with no residual
integral. For `F=2`, `b=c=e=1`, `a=d=0`, `g=2`, `f=1/2` the first rule
applies: `q=-(3/5) Exp[-2x] < 0` and `beta=-(Log[2]+1/2)/2` is not
an integer. The numerical check differentiates at three real points.
The complex rule also allows a nonzero `F` on the log cut: only the
exponent varies, and the same fixed `Log[F]` occurs throughout.

## Conditions of the sum rules

- `FreeQ` keeps the parameters independent of the integration variable.
  For example, allowing a variable `g` contributes `g' Cosh[u]` to `L'`
  but not to the derived logarithmic derivative.
- The selected mode coefficient must be nonzero (`g=-f` kills the first
  hyperbolic mode; `g=f` kills the second). `e=0` makes the Gauss
  denominator zero and leaves an exponential times a constant.
- `F=0` does not have a logarithm. Over the reals the written logarithm
  requires `F>0`; over the complexes a constant base requires only `F!=0`.
- At `beta=0` the written result divides by zero. At `beta=-1` with
  `n=-1`, `1+beta=0` is a singular Gauss parameter even though the
  original integrand can be regular (e.g. `g=2,f=1,e=1,F=Exp[3],b=c=1`).
- Both source and denominator powers must be defined locally, and the
  denominator power must be nonzero. A zero at `1-q=0` cannot be used
  even for `n=1` (the quotient as written divides by zero). For `n=-1`
  and real `q>1`, the source power can be defined but the Gauss head is
  not. For nonnegative integer `n` the Gauss series terminates and has no
  cut, though the quotient still excludes its zeros.
- The preference for a positive real mode when the competing mode is
  negative is an ordering choice, not a hypothesis in the derivative
  proof. For example, with `g=1,f=-3`, the second mode is positive and
  permits the real square root on the positive side of `L`.

The trigonometric primitive is proved only over the complexes because
its exponential coordinate contains the imaginary unit. The same order
and differential identity apply; no real-part operation is introduced.
