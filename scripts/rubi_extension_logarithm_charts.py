"""Translation recipes for conditional complex logarithm charts (§3.4)."""
import re
from itertools import product

from rubi_extension_conditional import ConditionalForm

PREFIX = 'integration.rubiExtension03_04'
NS = 'OSR.RubiExtension.Logarithms.'
QUADRATIC = 'f+g*x^2'
SOURCE_POWER = 'Unequal[d0,0] && (Element[p,Integers] || Less[Abs[Arg[d0]],Pi])'
ALIGNED_GUARD = 'FreeQ[{f,g,a,b,c,u,v,p},x] && EqQ[u*g-v*f,0] && NeQ[f*g,0]'
ALIGNED = '(a_.+b_.*Log[c_.*(u_.+v_.*x_^2)^p_.])'
POLE = 'Int[(a_.+b_.*Log[c_.*(f_.+g_.*x_^2)^p_.])/(e_.+h_.*x_),x]'


def chart_proof_name(rule, suffix):
    """Translate the written chart ID to its snake_case Lean theorem name."""
    name = re.sub(r'([A-Z]+)([A-Z][a-z])', r'\1_\2', rule.name)
    name = re.sub(r'([a-z0-9])([A-Z])', r'\1_\2', name)
    return NS + name.lower() + suffix


def slit(s):
    return f'Unequal[{s},0] && Less[Abs[Arg[{s}]],Pi]'


def conditional(value, *conditions):
    return f'ConditionalExpression[{value},{" && ".join(conditions)}]'


def with_(bindings, body):
    return f'With[{{{bindings}}},{body}]'


def aligned(recip=None, negative_r=False, negative_v=False):
    common = ('quadratic', 'logArgument', 'logFactor')
    if recip is not None:
        w = '1/y' if recip else 'y'
        rhs = conditional(with_('L=a+b*Log[w0]', '(-(L-2*b*p*Log[y])*Atanh[w]-'
                                'b*p*(PolyLog[2,1-y]+Log[y]*Log[1+y]+PolyLog[2,-y]))/r'),
                          'Unequal[x,0]', slit('q'), SOURCE_POWER, slit('w0'), slit('1-w'))
        rhs = with_(f'q={QUADRATIC},d0=u+v*x^2,r=Sqrt[f]',
                    with_('y=Sqrt[q]/r,w0=c*d0^p', with_(f'w={w}', rhs)))
        return f'Int[{ALIGNED}/(x_*Sqrt[f_.+g_.*x_^2]),x]', rhs, ALIGNED_GUARD, (
            'ArctanhConditionalStatement', (recip,), common)
    r = '-Sqrt[f]' if negative_r else 'Sqrt[f]'
    k = '-Sqrt[g]' if negative_v else 'Sqrt[g]'
    rhs = conditional(with_('A=Log[t0],L=a+b*Log[w0]',
                            '(A*(L-2*b*p*Log[1-z])-b*p*A^2+b*p*PolyLog[2,z])/k'),
                      slit('q'), SOURCE_POWER, slit('w0'), slit('t0'), slit('1-z'))
    rhs = with_(f'q={QUADRATIC},d0=u+v*x^2,r={r},k={k}', with_('s=Sqrt[q],w0=c*d0^p',
                with_('t0=(s+k*x)/r,z=-((s-k*x)/r)^2', rhs)))
    return f'Int[{ALIGNED}/Sqrt[f_.+g_.*x_^2],x]', rhs, ALIGNED_GUARD, (
        'EvenConditionalStatement', (negative_r, negative_v), (*common, 'chartRoot'))


def letter(z, recip):
    if recip:
        return (f'Log[1-1/{z}]+Log[{z}]', f'PolyLog[2,1/{z}]+Log[{z}]^2/2',
                f'{slit(f"1-1/{z}")} && Less[Abs[Arg[{z}]],Pi]')
    return f'Log[1-{z}]', f'-PolyLog[2,{z}]', slit(f'1-{z}')


def pole(negative, left, right=None):
    b, g, domain = letter('z', left)
    j = 'q-x' if negative else 'x-q'
    conditions = (SOURCE_POWER, slit('w0'), slit('j'), domain)
    helpers = ('quadratic', 'logArgument', 'logFactor', 'poleChartArgument',
               'complexLetterChartDomain', 'complexLetterLog', 'complexLetterDilog')
    if right is None:
        value = '((a+b*Log[w0]-b*p*bb)*Log[j]-b*p*Log[j]^2/2+b*p*gb)/h'
        rhs = with_(f'q=-e/h,d0={QUADRATIC}', with_(f'z=(x-q)/(-q-q),j={j},w0=c*d0^p',
                    conditional(with_(f'bb={b},gb={g}', value), *conditions)))
        constraint = 'NeQ[e*h,0] && EqQ[f+g*(e/h)^2,0]'
        statement = 'CoincidentPoleConditionalStatement', (negative, left), helpers
    else:
        c, h, domain_right = letter('w', right)
        value = '((a+b*Log[w0]-b*p*(bb+bc))*Log[j]+b*p*(gb+gc))/h'
        rhs = with_(f'q=-e/h,r=Sqrt[-f/g],d0={QUADRATIC}', with_(
            f'z=(x-q)/(r-q),w=(x-q)/(-r-q),j={j},w0=c*d0^p',
            conditional(with_(f'bb={b},bc={c},gb={g},gc={h}', value), *conditions, domain_right)))
        constraint = 'NeQ[g*h,0] && NeQ[f+g*(e/h)^2,0]'
        statement = 'DistinctPoleConditionalStatement', (negative, left, right), helpers
    return POLE, rhs, f'FreeQ[{{a,b,c,f,g,p,e,h}},x] && {constraint}', statement


def recipes():
    def sign(b):
        return 'Minus' if b else 'Plus'

    def mode(b):
        return 'R' if b else 'D'

    for b in (False, True):
        yield f'Arctanh{"Reciprocal" if b else "Direct"}Chart', aligned(recip=b)
    for a, b in product((False, True), repeat=2):
        yield 'EulerBaseChart' + sign(a) + sign(b), aligned(negative_r=a, negative_v=b)
        yield 'SimplePoleAtRootChart' + mode(b) + sign(a), pole(a, b)
    for a, b, c in product((False, True), repeat=3):
        yield 'SimplePoleChart' + mode(b) + mode(c) + sign(a), pole(a, b, c)


def conditional_form(rule):
    for short, (pattern, result, selectors, (prop, flags, helpers)) in recipes():
        if rule.id == PREFIX + short and rule.path.name == '3.4.m':
            signature = ': ' + prop + ''.join(' true' if b else ' false' for b in flags)
            definitions = {NS + key: DEFINITIONS[key] for key in (prop, *helpers)}
            return ConditionalForm(pattern, result, selectors,
                                   {'complex': (chart_proof_name(rule, '_holds_complex'), signature)}, definitions)
    return None


# Includes the derivative, its local hypotheses, and the helper meanings.
DEFINITIONS = {
    'ArctanhConditionalStatement': '''(recip : Bool) : Prop :=
  ∀ (a b c d f g p x : ℂ), f ≠ 0 → g ≠ 0 → x ≠ 0 →
  quadratic f g x ∈ slitPlane →
  PowerExtension.complex.powDefined (d * quadratic f g x) p →
  logArgument PowerExtension.complex c d f g p x ∈ slitPlane →
  let r := sqrt f
  let Y := fun t => sqrt (quadratic f g t)/r
  let w := fun t => if recip then (Y t)⁻¹ else Y t
  let L := logFactor PowerExtension.complex log a b c d f g p
  1-w x ∈ slitPlane →
  HasDerivAt (fun t => (-(L t-2*b*p*log (Y t))*arctanh (w t) - b*p*(
    Heads.complexPolyLog 2 (1-Y t) + log (Y t)*log (1+Y t) +
    Heads.complexPolyLog 2 (-Y t)))/r) (L x/(x*sqrt (quadratic f g x))) x''',
    'chartRoot': '''(negative : Bool) (z : ℂ) : ℂ := if negative then -sqrt z else sqrt z''',
    'CoincidentPoleConditionalStatement': '''(negative recip : Bool) : Prop :=
  ∀ (a b c f g p e h x : ℂ), e ≠ 0 → h ≠ 0 →
  quadratic f g (-e/h) = 0 →
  PowerExtension.complex.powDefined (quadratic f g x) p →
  logArgument PowerExtension.complex c 1 f g p x ∈ slitPlane →
  let q := -e/h
  let Z := fun t => (t-q)/(-q-q)
  let L := logFactor PowerExtension.complex log a b c 1 f g p
  let E := fun t => log (poleChartArgument negative q t)
  poleChartArgument negative q x ∈ slitPlane → Z x ∈ complexLetterChartDomain recip →
  HasDerivAt (fun t => ((L t-b*p*complexLetterLog recip (Z t))*E t -
    b*p*(E t)^2/2+b*p*complexLetterDilog recip (Z t))/h) (L x/(e+h*x)) x''',
    'complexLetterChartDomain': '''(recip : Bool) : Set ℂ :=
  {z | z ≠ 0 ∧ if recip then z⁻¹ ∈ Heads.polyLogPlane ∧ z ∈ Complex.slitPlane
    else z ∈ Heads.polyLogPlane}''',
    'complexLetterDilog': '''(recip : Bool) (z : ℂ) : ℂ :=
  if recip then Heads.complexPolyLog 2 z⁻¹+(Complex.log z)^2/2
  else -Heads.complexPolyLog 2 z''',
    'complexLetterLog': '''(recip : Bool) (z : ℂ) : ℂ :=
  if recip then Complex.log (1-z⁻¹)+Complex.log z else Complex.log (1-z)''',
    'DistinctPoleConditionalStatement': '''(negative leftRecip rightRecip : Bool) : Prop :=
  ∀ (a b c f g p e h x : ℂ), g ≠ 0 → h ≠ 0 →
  quadratic f g (-e/h) ≠ 0 →
  PowerExtension.complex.powDefined (quadratic f g x) p →
  logArgument PowerExtension.complex c 1 f g p x ∈ slitPlane →
  let q := -e/h
  let r := ComplexFunctions.sqrt (-f/g)
  let Z := fun t => (t-q)/(r-q)
  let W := fun t => (t-q)/(-r-q)
  let L := logFactor PowerExtension.complex log a b c 1 f g p
  let E := fun t => log (poleChartArgument negative q t)
  poleChartArgument negative q x ∈ slitPlane →
  Z x ∈ complexLetterChartDomain leftRecip → W x ∈ complexLetterChartDomain rightRecip →
  HasDerivAt (fun t => ((L t-b*p*(complexLetterLog leftRecip (Z t)+
      complexLetterLog rightRecip (W t)))*E t +
      b*p*(complexLetterDilog leftRecip (Z t)+complexLetterDilog rightRecip (W t)))/h)
    (L x/(e+h*x)) x''',
    'EvenConditionalStatement': '''(negativeR negativeV : Bool) : Prop :=
  ∀ (a b c d f g p x : ℂ), f ≠ 0 → g ≠ 0 →
  quadratic f g x ∈ slitPlane →
  PowerExtension.complex.powDefined (d*quadratic f g x) p →
  logArgument PowerExtension.complex c d f g p x ∈ slitPlane →
  let r := chartRoot negativeR f
  let v := chartRoot negativeV g
  let S := fun t => sqrt (quadratic f g t)
  let T := fun t => (S t+v*t)/r
  let Z := fun t => -((S t-v*t)/r)^2
  let A := fun t => log (T t)
  let L := logFactor PowerExtension.complex log a b c d f g p
  T x ∈ slitPlane → 1-Z x ∈ slitPlane →
  HasDerivAt (fun t => (A t*(L t-2*b*p*log (1-Z t))-b*p*(A t)^2+
    b*p*Heads.complexPolyLog 2 (Z t))/v) (L x/S x) x''',
    'logArgument': '''(P : PowerExtension I) (c d f g p x : K) : K :=
  c * P.pow (d * quadratic f g x) p''',
    'logFactor': '''(P : PowerExtension I) (log : K → K) (a b c d f g p x : K) : K :=
  a + b * log (logArgument P c d f g p x)''',
    'poleChartArgument': '''(negative : Bool) (q z : ℂ) : ℂ :=
  if negative then q-z else z-q''',
    'quadratic': '''(f g x : K) : K := f + g * x ^ 2''',
}
