"""Typed local charts for substitutions of composed binomial powers."""
from rubi_extension_conditional import ConditionalForm
from rubi_extension_forms import RecordForm

SECTIONS = ('9.3.m',)
NS = 'OSR.RubiExtension.ComposedPowers.'
PREFIX = 'rubiExtension09_03Composed'


def slit(s):
    return f'Unequal[{s},0] && Less[Abs[Arg[{s}]],Pi]'


def regular(s, p):
    return f'Unequal[{s},0] && (Element[{p},Integers] || Less[Abs[Arg[{s}]],Pi])'


def conditional(value, *conditions):
    return 'ConditionalExpression[' + value + ',' + ' && '.join(conditions) + ']'


def bind(variables, value):
    return 'With[{' + variables + '},' + value + ']'


def conditional_form(rule):
    if not rule.name.startswith(PREFIX):
        return None
    flavor = rule.name.removeprefix(PREFIX)
    if flavor in ('DirectPole', 'ReciprocalPole'):
        stem = 'direct_pole' if flavor == 'DirectPole' else 'reciprocal_pole'
        if flavor == 'DirectPole':
            variables = 'z=x/h,a=p+1'
            value = '(-h)^(-l)*(x^a/a)*Hypergeometric2F1[l,a,a+1,z]'
        else:
            variables = 'z=h/x,v=1/x,a=l-p-1'
            value = '-(v^a/a)*Hypergeometric2F1[l,a,a+1,z]'
        result = bind('h=-g,l=-j', bind(variables, conditional(value, slit('x'), 'Unequal[x-h,0]', slit('1-z'))))
        return ConditionalForm(
            'Int[x_^p_*(x_+g_)^j_,x]', result,
            'FreeQ[{g,j,p},x] && NeQ[g,0] && ILtQ[j,0] && Not[IntegerQ[p]]',
            {dom: (NS + stem + '_holds_' + dom, f': {flavor}Statement PowerExtension.{dom} {suffix}')
             for dom, suffix in (('real', 'realHypergeometric2F1 (· < 1)'),
                                 ('complex', 'hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane)'))},
            {NS + flavor + 'Statement': DEFINITIONS[flavor + 'Statement']})
    if flavor == 'PositiveLattice':
        params = 'cc=Binomial[k-1,i]*(-c)^(k-1-i),aa=(i+1)/q'
        summand = 'If[EqQ[cc,0],0,cc*(w^(i+1)/(i+1)*Hypergeometric2F1[-p,aa,aa+1,z])]'
        value = '(e*x)^m*x/xx^k*(t^p/(1-z)^p)/(n*d^k)*Sum[' + bind(params, summand) + ',{i,0,k-1}]'
        resonance = 'Not[MemberQ[Table[' + bind(params, 'NeQ[cc,0] && IntegerQ[aa] && LeQ[aa,0]') + ',{i,0,k-1}],True]]'
        result = conditional(value, regular('x', 'n'), regular('e*x', 'm'), regular('w', 'q'),
                             regular('t', 'p'), slit('1-z'), resonance)
        result = bind('k=(m+1)/n,xx=x^n', bind('w=c+d*xx', bind('z=-(b/a)*w^q,t=a+b*w^q', result)))
        return ConditionalForm(
            'Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x]', result,
            'FreeQ[{a,b,c,d,e,m,n,p,q},x] && NeQ[a*d*n*q,0] && IGtQ[(m+1)/n,0]',
            {dom: (NS+'positive_lattice_holds_'+dom, f': PositiveLatticeStatement PowerExtension.{dom} {suffix}')
             for dom, suffix in (('real', 'realHypergeometric2F1 (· < 1)'),
                                 ('complex', 'hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane)'))},
            {NS+k: DEFINITIONS[k] for k in ('PositiveLatticeStatement', 'positiveCoefficient',
                                           'positiveTerm', 'positiveArgument', 'latticeScale', 'innerBase')})
    if flavor == 'PolynomialLattice':
        value = 'e^m/(n*d^k)*Subst[Int[(x-c)^(k-1)*(a+b*x^q)^p,x],x,w]'
        return ConditionalForm(
            'Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x]',
            bind('k=(m+1)/n,w=c+d*x^n', conditional(value, regular('w', 'q'), regular('a+b*w^q', 'p'))),
            'FreeQ[{a,b,c,d,e,m,n,p,q},x] && NeQ[d*e,0] && IGtQ[n,0] && IGtQ[(m+1)/n,0]',
            {dom: (NS+'polynomial_lattice_holds_'+dom, f': PolynomialLatticeStatement PowerExtension.{dom}')
             for dom in ('real', 'complex')},
            {NS + 'PolynomialLatticeStatement': DEFINITIONS['PolynomialLatticeStatement']})
    if flavor not in ('InnerPower', 'Lattice'):
        return None
    inner = flavor == 'InnerPower'
    if inner:
        value = '(e*x)^m*x/xx^k*j/(n*d^k)*Subst[Int[x^(j-1)*(x^j-c)^(k-1)*(a+b*x)^p,x],x,u]'
    else:
        value = '(e*x)^m*x/xx^k/(n*d^k)*Subst[Int[(x-c)^(k-1)*(a+b*x^q)^p,x],x,w]'
    result = conditional(value, regular('x', 'n'), regular('e*x', 'm'), regular('w', 'q'),
                         regular('a+b*u' if inner else 'a+b*w^q', 'p'),
                         '(GreaterEqual[k,1] || Unequal[u^j,c])' if inner else
                         '(GreaterEqual[k,1] || Unequal[w,c])')
    if inner:
        result = bind('u=w^q', result)
    result = bind('k=(m+1)/n,'+('j=1/q,' if inner else '')+'xx=x^n', bind('w=c+d*xx', result))
    selectors = 'FreeQ[{a,b,c,d,e,m,n,p,q},x] && '
    selectors += ('NeQ[d*n*q,0]' if inner else 'NeQ[d*n,0]') + ' && IntegerQ[(m+1)/n] && (NeQ[c,0] || NeQ[d,1] || NeQ[n,1])'
    if inner:
        selectors += ' && MemberQ[{1,-1,2,-2},1/q]'
    stem = 'inner_power' if inner else 'lattice'
    return ConditionalForm(
        'Int[(e_.*x_)^m_.*(a_+b_.*(c_+d_.*x_^n_.)^q_)^p_,x]', result, selectors,
        {dom: (NS+stem+'_holds_'+dom, f': {flavor}Statement PowerExtension.{dom}')
         for dom in ('real', 'complex')},
        {NS+k: DEFINITIONS[k] for k in (flavor+'Statement', 'innerBase', 'latticeScale')})


FORM = RecordForm(conditional=conditional_form)

# Expected translations of the local conditions and results.
DEFINITIONS = {
    'DirectPoleStatement': '''(P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (h p t : K) (l : ℕ), 0 < l → h ≠ 0 → (∀ k : ℤ, p ≠ k) →
    P.powDefined t p → t ≠ h → Off (t / h) →
    HasDerivAt (fun x => (-h) ^ (-(l : ℤ)) * (P.pow x (p + 1) / (p + 1) *
      F (l : K) (p + 1) (p + 1 + 1) (x / h))) (P.pow t p / (t - h)^l) t''',
    'ReciprocalPoleStatement': '''(P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (h p t : K) (l : ℕ), 0 < l → h ≠ 0 → (∀ k : ℤ, p ≠ k) →
    P.powDefined t p → t ≠ h → Off (h / t) →
    HasDerivAt (fun x => -(P.pow x⁻¹ ((l : K) - p - 1) / ((l : K) - p - 1) *
      F (l : K) ((l : K) - p - 1) ((l : K) - p - 1 + 1) (h / x))) (P.pow t p / (t - h)^l) t''',
    'LatticeStatement': '''(P : PowerExtension I) : Prop :=
  ∀ (a b c d e m n p q t : K) (k : ℤ) (G : K → K),
    d ≠ 0 → n ≠ 0 → m+1 = (k : K)*n → P.powDefined t n → P.powDefined (e*t) m →
    P.powDefined (innerBase P c d n t) q →
    P.powDefined (a+b*P.pow (innerBase P c d n t) q) p →
    (k ≥ 1 ∨ innerBase P c d n t ≠ c) →
    HasDerivAt G ((innerBase P c d n t-c)^(k-1) *
      P.pow (a+b*P.pow (innerBase P c d n t) q) p) (innerBase P c d n t) →
    HasDerivAt (fun x => latticeScale P e m n k x / (n*d^k) * G (innerBase P c d n x))
      (P.pow (e*t) m * P.pow (a+b*P.pow (innerBase P c d n t) q) p) t''',
    'InnerPowerStatement': '''(P : PowerExtension I) : Prop :=
  ∀ (a b c d e m n p q t : K) (k j : ℤ) (G : K → K),
    d ≠ 0 → n ≠ 0 → m+1 = (k : K)*n → (j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2) →
    q * (j : K) = 1 → P.powDefined t n → P.powDefined (e*t) m →
    P.powDefined (innerBase P c d n t) q →
    let U := fun x => P.pow (innerBase P c d n x) q
    P.powDefined (a+b*U t) p → (k ≥ 1 ∨ U t^j ≠ c) →
    HasDerivAt G (U t^(j-1) * (U t^j-c)^(k-1) * P.pow (a+b*U t) p) (U t) →
    HasDerivAt (fun x => latticeScale P e m n k x * (j : K) / (n*d^k) * G (U x))
      (P.pow (e*t) m * P.pow (a+b*U t) p) t''',
    'innerBase': '''(P : PowerExtension I) (c d n x : K) : K :=
  c + d * P.pow x n''',
    'latticeScale': '''(P : PowerExtension I) (e m n : K) (k : ℤ) (x : K) : K :=
  P.pow (e*x) m * x / P.pow x n ^ k''',
    'PolynomialLatticeStatement': '''(P : PowerExtension I) : Prop :=
  ∀ (a b c d e p q t : K) (m n k : ℕ) (G : K → K),
    d ≠ 0 → e ≠ 0 → 0 < n → 0 < k → m+1 = k*n →
    let W := fun x : K => c + d*x^n
    P.powDefined (W t) q → P.powDefined (a+b*P.pow (W t) q) p →
    HasDerivAt G ((W t-c)^(k-1) * P.pow (a+b*P.pow (W t) q) p) (W t) →
    HasDerivAt (fun x => e^m / ((n : K)*d^k) * G (W x))
      ((e*t)^m * P.pow (a+b*P.pow (W t) q) p) t''',
    'PositiveLatticeStatement': '''(P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (a b c d e m n p q t : K) (N : ℕ),
    a ≠ 0 → d ≠ 0 → n ≠ 0 → q ≠ 0 → m+1 = ((N+1 : ℕ) : K)*n →
    P.powDefined t n → P.powDefined (e*t) m →
    let W := innerBase P c d n
    let Z := positiveArgument P a b q
    let T := fun w => a+b*P.pow w q
    P.powDefined (W t) q → P.powDefined (T (W t)) p →
    P.powDefined (1-Z (W t)) p → Off (Z (W t)) →
    (∀ i ∈ Finset.range (N+1), positiveCoefficient c N i ≠ 0 →
      ¬IsNonpositiveInteger (((i+1 : ℕ) : K) / q)) →
    HasDerivAt (fun x => latticeScale P e m n (((N+1 : ℕ) : ℤ)) x *
      (P.pow (T (W x)) p / P.pow (1-Z (W x)) p) / (n*d^(N+1)) *
      ∑ i ∈ Finset.range (N+1), positiveTerm F c p q N i (W x) (Z (W x)))
      (P.pow (e*t) m * P.pow (T (W t)) p) t''',
    'positiveCoefficient': '''(c : K) (N i : ℕ) : K :=
  (N.choose i : K) * (-c)^(N-i)''',
    'positiveTerm': '''(F : K → K → K → K → K) (c p q : K) (N i : ℕ) (w z : K) : K := by
  classical
  let C := positiveCoefficient c N i
  exact if C = 0 then 0 else
    C * (w^(i+1) / ((i+1 : ℕ) : K) * F (-p) (((i+1 : ℕ) : K) / q) (((i+1 : ℕ) : K) / q + 1) z)''',
    'positiveArgument': '''(P : PowerExtension I) (a b q w : K) : K :=
  -(b/a)*P.pow w q''',
}
