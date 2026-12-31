"""Typed downvalue and local-domain translation for the reciprocal Gauss chart."""
from rubi_restated import term

ID = 'integration.rubiExtension04_07ReciprocalGaussChart'
PROPOSITION = 'ReciprocalGaussChart'


def check_rubi(rule):
    expected = (
        'Int[E^(r_.*x_)*G_[c_.+d_.*x_]^n_.,x]',
        """With[{s=Switch[G,Sec,-1,Csc,1],k=Switch[G,Sec,2,Csc,2*I],p=r-I*n*d},
          With[{q=p/(-2*I*d),z=s*E^(-2*I*(c+d*x))},
            ConditionalExpression[k^n*E^(-I*n*(c+d*x))*E^(r*x)/p*Hypergeometric2F1[n,q,1+q,z],
              Not[Element[q,Integers] && LessEqual[q,0]] && (Unequal[Arg[z],0] || Less[Abs[z],1])]]]""",
        'FreeQ[{r,c,d,n},x] && MemberQ[{Sec,Csc},G] && IGtQ[n,0] && NeQ[d,0]')
    if (rule.pattern, rule.result, rule.guards) != tuple(map(term, expected)):
        raise ValueError(f'{rule.id}: differs from the complex reciprocal Gauss schema')


# The Mathematica Arg/Abs test excludes exactly the real ray [1, infinity),
# and 1-z is on the complex slit plane exactly off that ray.
DEFINITIONS = {
    'gaussSign': '''(sine : Bool) : ℂ := if sine then 1 else -1''',
    'gaussScale': '''(sine : Bool) : ℂ := if sine then 2*I else 2''',
    'gaussAngular': '''(sine : Bool) (v : ℂ) : ℂ :=
  if sine then (Complex.sin v)⁻¹ else (Complex.cos v)⁻¹''',
    'gaussArgument': '''(sine : Bool) (v : ℂ) : ℂ :=
  gaussSign sine * Complex.exp (-2*I*v)''',
    'gaussRate': '''(r d : ℂ) (n : ℕ) : ℂ := r-I*n*d''',
    'gaussParameter': '''(r d : ℂ) (n : ℕ) : ℂ := gaussRate r d n / (-2*I*d)''',
    'ReciprocalGaussChart': ''': Prop :=
  ∀ (sine : Bool) (r c d x : ℂ) (n : ℕ), 0 < n → d ≠ 0 →
    ¬IsNonpositiveInteger (gaussParameter r d n) →
    1-gaussArgument sine (c+d*x) ∈ Complex.slitPlane →
    HasDerivAt (fun t => gaussScale sine^n * Complex.exp (-I*n*(c+d*t)) *
      Complex.exp (r*t) / gaussRate r d n *
      hypergeometric2F1 n (gaussParameter r d n) (1+gaussParameter r d n)
        (gaussArgument sine (c+d*t)))
      (Complex.exp (r*x) * gaussAngular sine (c+d*x)^n) x''',
}
