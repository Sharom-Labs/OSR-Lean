# Exponential normalizations with released continuations

In the following two cases the measure is the number of noncanonical or
paired angle factors in the residual integral; factors outside `Int` are
not counted. The rules are tried after the released angle rules. This is
a comparison of rule patterns and results in the Rubi 4.17.3.0 table.

- **73212** uses the equal-order sine/cosecant normalization. Write
  `W=F^(c*(a+b*x))` and `u=d+e*x`. It leaves the quotient
  `Sqrt[f*Sin[u]]*Sqrt[g*Csc[u]]/1` outside `Int[W,x]`. The original
  reciprocal must still be defined; pointwise multiplication of the
  square roots is not replaced by a square root of the product. The
  residual has no angle factors. For nonzero rate it matches §2.3 #9
  with exponent `0+c*(a+b*x)`; the result is `W/(b*c*Log[F])` and there
  is no residual. At constant rate zero the remaining constant density
  integrates to `x*W`. No released continuation reintroduces the pair.
- **73228** uses the equal-order cosine/tangent normalization. It
  removes one angle factor, leaving `Int[W*Sqrt[Sin[u]],x]` with
  `Sqrt[f*Cos[u]]*Sqrt[g*Tan[u]]/Sqrt[Sin[u]]` outside, on the common
  written domain. For example `F=2`, `a=d=0`, `b=c=e=f=g=1` and
  `0<x<Pi/2` meet the normalization conditions. When a negative real
  orientation is selected the written sine is `Sin[-u]` instead.
  The residual on the complex domain matches §4.7.7 #9: it replaces the
  only sine power by `Exp[-I*u/2]*(Exp[2*I*u]-1)^(1/2)` in `Int`, with
  its own locally constant factor. The remaining exponential-binomial
  shape matches §2.3 #68 at `p=1/2`, and returns a Gauss expression,
  not another `Int`. No released step on this path recreates a product
  of weighted cosine and tangent powers. The real interpretation of
  this released complex continuation is not claimed here.

For the normalization, `FreeQ` is necessary: for instance if `f=x`,
its power contributes a nonconstant factor to the supposed quotient.
Equal order is necessary: orders `1` and `2` on sine and cosecant leave
`1/Sin[u]`, not a constant; orders `1` and `2` on cosine and tangent
leave `Sin[u]^2/Cos[u]`, not `Sin[u]`. The quotient cannot be taken
at a zero of its denominator, nor may it remove an original pole.
