"""Typed translation of the signed ProductLog charts and exponential moments.

The general rule-data reader does not encode a chart-local substitution into
one or two primitive functions, or PFQ parameter lists. Check every written
selector, argument and result, then check the concrete Lean statements.
"""
from rubi_restated import term

FILE = '8.9.m'
PREFIX = 'integration.rubiExtension08_09'
NS = 'OSR.RubiExtension.Lambert.'


def pullback(sign, shape):
    # `u` is exactly 1, x, or Power[x, m], never a general x-dependent weight.
    wpat = 'ProductLog[a_.*x_^n_.]'
    powered = shape != 'JacobianOnly'
    cancels = shape != 'Power'
    integrand = 'u_.*(c_.*' + wpat + ')^p_.' if powered else 'u_.'
    if cancels:
        integrand += '/(d_+d_.*' + wpat + ')'
    wp = '(c*w)^p' if powered else '1'
    order = 'p+r' if powered else 'r'
    v = 'w' if sign == 1 else '-w'
    s = 'r' if sign == 1 else '-r'
    part = 'Subst[Int[E^(R*x)*x^(q-1),x],x,v]'
    if cancels:
        part += '/(n*d)'
    else:
        op = '+' if sign == 1 else '-'
        part = f'({part} {op} Subst[Int[E^(R*x)*x^q,x],x,v])/n'
    scales = 'Unequal[n,0]' + (' && Unequal[d,0]' if cancels else '')
    return (
        f'Int[{integrand},x]',
        f'''With[{{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n}},
  With[{{r=(m+1)/n,w=ProductLog[z]}},
    With[{{v={v},R={s},q={order}}},
      ConditionalExpression[(x*u*{wp}/(Exp[R*v]*v^q))*({part}),
        {scales} && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
        Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]]''',
        'FreeQ[{a,n' + (',c,p' if powered else '') + (',d' if cancels else '') + '},x] && '
        'NeQ[a,0] && NeQ[n,0]' + (' && NeQ[d,0]' if cancels else '') +
        ' && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))',
    )


MOMENTS = {
    'NegativeMomentStep': (
        'Int[E^(r_.*x_)*x_^k_,x]',
        'ConditionalExpression[(r*Int[E^(r*x)*x^(k+1),x]-Exp[r*x]*x^(k+1))/(-k-1),Unequal[x,0]]',
        'FreeQ[{r,k},x] && ILtQ[k,-1]',
        'negative_moment_step',
    ),
    'LogarithmicMoment': (
        'Int[E^(r_.*x_)/x_,x]',
        '''ConditionalExpression[Log[x]+r*x*HypergeometricPFQ[{1,1},{2,2},r*x],
  Unequal[x,0] && Less[Abs[Arg[x]],Pi]]''',
        'FreeQ[r,x]',
        'logarithmic_moment',
    ),
    'OrdinaryMoment': (
        'Int[E^(r_.*x_)*x_^k_.,x]',
        '''With[{s=k+1},ConditionalExpression[x^s/s*HypergeometricPFQ[{s},{1+s},r*x],
  Unequal[x,0] && (Element[s,Integers] || Less[Abs[Arg[x]],Pi]) &&
  Not[Element[s,Integers] && LessEqual[s,0]]]]''',
        'FreeQ[{r,k},x]',
        'ordinary_moment',
    ),
}


def schemas():
    for shape in ('Power', 'JacobianPower', 'JacobianOnly'):
        for sign, mode in ((1, 'Positive'), (-1, 'Negative')):
            yield PREFIX + shape + mode + 'Chart', pullback(sign, shape), 'monomial_pullback'
    for name, (*recipe, kernel) in MOMENTS.items():
        yield PREFIX + name, recipe, kernel


def check_rubi(rule):
    for name, recipe, kernel in schemas():
        if rule.id == name:
            for label, actual, want in zip(('pattern', 'result', 'selectors'),
                                           (rule.pattern, rule.result, rule.guards), recipe, strict=True):
                if actual != term(want):
                    raise ValueError(f'{name}: {label} differs from the signed ProductLog schema')
            return kernel
    raise ValueError(f'{rule.id}: no typed ProductLog schema')


# Written derivative statements, with explicit domain-specific interpretations.
SIGNATURES = {
    'logarithmic_moment_holds_real': '''{r t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun v => Real.log v + (r * v) * realHypergeometricPFQ {1, 1} {2, 2} (r * v))
      (Real.exp (r * t) / t) t''',
    'logarithmic_moment_holds_complex': '''{r t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.log v + (r * v) * hypergeometricPFQ {1, 1} {2, 2} (r * v))
      (Complex.exp (r * t) / t) t''',
    'monomial_pullback_holds_real': '''{E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.productLog])
    {a c d m n p τ t : ℝ} (cancel : Bool) (ha : a ≠ 0) (hn₀ : n ≠ 0)
    (hτ : τ = 1 ∨ τ = -1) (hd : cancel = true → d ≠ 0) {J S : ℝ → ℝ} :
    let P := PowerExtension.realWithHeads E
    let W := Heads.realProductLog
    let w := fun v => W (a * P.pow v n)
    let V := coordinate P W a n τ
    let r := (m + 1) / n
    let q := p + r
    P.powDefined t n → P.powDefined t m → P.powDefined (c * w t) p →
    (-Real.exp (-1) < a * P.pow t n) → (0 < V t) →
    HasDerivAt J (Real.exp (τ * r * V t) * P.pow (V t) (q - 1)) (V t) →
    (cancel = false → HasDerivAt S (Real.exp (τ * r * V t) * P.pow (V t) q) (V t)) →
    HasDerivAt (fun v => carrier P W a c m n p τ v *
      (if cancel then J (V v) / (n * d) else (J (V v) + τ * S (V v)) / n))
      (if cancel then P.pow t m * P.pow (c * w t) p / (d * (1 + w t))
        else P.pow t m * P.pow (c * w t) p) t''',
    'monomial_pullback_holds_complex': '''{E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.productLog])
    {a c d m n p τ t : ℂ} (cancel : Bool) (ha : a ≠ 0) (hn₀ : n ≠ 0)
    (hτ : τ = 1 ∨ τ = -1) (hd : cancel = true → d ≠ 0) {J S : ℂ → ℂ} :
    let P := PowerExtension.complexWithHeads E
    let W := Heads.complexProductLog
    let w := fun v => W (a * P.pow v n)
    let V := coordinate P W a n τ
    let r := (m + 1) / n
    let q := p + r
    P.powDefined t n → P.powDefined t m → P.powDefined (c * w t) p →
    (a * P.pow t n ∈ Heads.productLogPlane) → (V t ∈ Complex.slitPlane) →
    HasDerivAt J (Complex.exp (τ * r * V t) * P.pow (V t) (q - 1)) (V t) →
    (cancel = false → HasDerivAt S (Complex.exp (τ * r * V t) * P.pow (V t) q) (V t)) →
    HasDerivAt (fun v => carrier P W a c m n p τ v *
      (if cancel then J (V v) / (n * d) else (J (V v) + τ * S (V v)) / n))
      (if cancel then P.pow t m * P.pow (c * w t) p / (d * (1 + w t))
        else P.pow t m * P.pow (c * w t) p) t''',
    'negative_moment_step_holds_real': '''{J : ℝ → ℝ} {r t : ℝ}
    (k : ℕ) (ht : t ≠ 0) (hJ : HasDerivAt J (Real.exp (r * t) / t ^ (k + 1)) t) :
    HasDerivAt (fun v => (r * J v - Real.exp (r * v) / v ^ (k + 1)) / (↑k + 1))
      (Real.exp (r * t) / t ^ (k + 2)) t''',
    'negative_moment_step_holds_complex': '''{J : ℂ → ℂ} {r t : ℂ}
    (k : ℕ) (ht : t ≠ 0) (hJ : HasDerivAt J (Complex.exp (r * t) / t ^ (k + 1)) t) :
    HasDerivAt (fun v => (r * J v - Complex.exp (r * v) / v ^ (k + 1)) / (↑k + 1))
      (Complex.exp (r * t) / t ^ (k + 2)) t''',
    'ordinary_moment_holds_real': '''{s r t : ℝ} (hs : ¬IsNonpositiveInteger s)
    (hp : PowerExtension.real.powDefined t s) :
    HasDerivAt (fun v => v ^ s / s * realHypergeometricPFQ {s} {s + 1} (r * v))
      (Real.exp (r * t) * t ^ (s - 1)) t''',
    'ordinary_moment_holds_complex': '''{s r t : ℂ} (hs : ¬IsNonpositiveInteger s)
    (hp : PowerExtension.complex.powDefined t s) :
    HasDerivAt (fun v => v ^ s / s * hypergeometricPFQ {s} {s + 1} (r * v))
      (Complex.exp (r * t) * t ^ (s - 1)) t''',
}


# The chart depends on the definitions, not only their names.
DEFINITIONS = {
    'carrier': '''(P : PowerExtension I) (W : 𝕜 → 𝕜) (a c m n p τ x : 𝕜) : 𝕜 :=
  let w := W (a * P.pow x n)
  let v := coordinate P W a n τ x
  let r := (m + 1) / n
  x * P.pow x m * P.pow (c * w) p / (I.exp (τ * r * v) * P.pow v (p + r))''',
    'coordinate': '''(P : PowerExtension I) (W : 𝕜 → 𝕜) (a n τ x : 𝕜) : 𝕜 :=
  τ * W (a * P.pow x n)''',
}
