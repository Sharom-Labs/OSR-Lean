"""Written chart profiles for the quartic quotient families."""
from rubi_extension_conditional import ConditionalForm
from rubi_extension_forms import RecordForm

# The rules of 1.2.1.3 finish what the reciprocal charts leave.
SECTIONS = ('1.2.1.3.m', '1.2.2.7.m', '1.2.2.8.m')
NS = 'OSR.RubiExtension.QuarticQuotients.'
SYMBOLIC_NS = 'OSR.RubiExtension.Trinomials.SymbolicBinomialOrder.'

# The pure quartics and linear weights are literal patterns; a missing
# middle or highest term is not a free coefficient of the matcher.
VARIANTS = {
    'WeightedSymbolic': (False, False, 'weighted_symbolic'),
    'LinearSymbolic': (False, True, 'linear_symbolic'),
    'PureWeightedSymbolic': (True, False, 'pure_weighted_symbolic'),
    'PureLinearSymbolic': (True, True, 'pure_linear_symbolic'),
}


def symbolic_form(variant):
    pure, linear, stem = VARIANTS[variant]
    wt = 'A_.+B_.*x_^2' if linear else 'A_.+B_.*x_^2+C_.*x_^4'
    den = 'a_.+c_.*x_^4' if pure else 'a_.+b_.*x_^2+c_.*x_^4'
    constants = (['a'] + ([] if pure else ['b']) + ['c', 'd', 'e', 'A', 'B']
                 + ([] if linear else ['C']) + ['q'])
    middle = '0' if pure else 'b'
    top = '0' if linear else 'C'
    disc = '-4*a*c' if pure else 'b^2-4*a*c'
    pattern = f'Int[({wt})*(d_.+e_.*x_^2)^q_*({den})^(-2),x]'
    result = f'''With[{{delta = Sqrt[{disc}]}},
    With[{{r = (-{middle}+delta)/(2*c), s = (-{middle}-delta)/(2*c)}},
      With[{{wr = A+B*r+{top}*r^2, ws = A+B*s+{top}*s^2, z = -e*x^2/d}},
        With[{{ar = ((B+2*{top}*r)*(r-s)-2*wr)/(r-s)^3/(-r), br = wr/((r-s)^2*r^2),
               as = ((B+2*{top}*s)*(s-r)-2*ws)/(s-r)^3/(-s), bs = ws/((s-r)^2*s^2)}},
          ConditionalExpression[
            (d^q/c^2)*(If[EqQ[ar,0],0,ar*x*AppellF1[1/2,-q,1,3/2,z,x^2/r]]
                     + If[EqQ[br,0],0,br*x*AppellF1[1/2,-q,2,3/2,z,x^2/r]]
                     + If[EqQ[as,0],0,as*x*AppellF1[1/2,-q,1,3/2,z,x^2/s]]
                     + If[EqQ[bs,0],0,bs*x*AppellF1[1/2,-q,2,3/2,z,x^2/s]]),
            Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
            Unequal[1-x^2/r,0] && ((EqQ[ar,0] && EqQ[br,0]) || Less[Abs[Arg[1-x^2/r]],Pi]) &&
            Unequal[1-x^2/s,0] && ((EqQ[as,0] && EqQ[bs,0]) || Less[Abs[Arg[1-x^2/s]],Pi])]]]]]'''
    selectors = ('FreeQ[{' + ','.join(constants) + '},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && '
                 f'NeQ[{disc},0] && Not[IntegerQ[2*q]]')
    values = f'{str(pure).lower()} {str(linear).lower()}'
    statements = {domain: (NS + stem + '_holds_' + domain, f': {kind}QuarticSymbolicStatement {values}')
                  for domain, kind in [('real', 'Real'), ('complex', 'Complex')]}
    return ConditionalForm(pattern, result, selectors, statements, DEFINITIONS)


RECIPROCAL_NS = NS + 'WrittenReciprocal.'
RECIPROCAL_VARIANTS = {
    section: {f'{"Pure" if pure else ""}{label}Reciprocal': (pure, monomial, degree)
              for pure in (False, True)
              for degree, label in ((1, 'Linear'), (2, 'Quadratic'), (3, 'Cubic'))
              if monomial or degree < 3}
    for section, monomial in [('07', False), ('08', True)]
}

RECIPROCAL_VARIANTS['08'].update({
    'CubicUnshiftedReciprocal': (False, False, 3),
    'PureCubicUnshiftedReciprocal': (True, False, 3),
})


def reciprocal_form(section, variant):
    pure, monomial, degree = RECIPROCAL_VARIANTS[section][variant]
    coefficients = 'ABCD'[:degree+1]
    wt = '+'.join(f'{a}_.' + (f'*x_^{2*i}' if i else '') for i, a in enumerate(coefficients))
    b = '0' if pure else 'b'
    den = 'a_.+c_.*x_^4' if pure else 'a_.+b_.*x_^2+c_.*x_^4'
    mono = 'x_^m_*' if monomial else ''
    pattern = f'Int[{mono}({wt})*(d_.+e_.*x_^2)^q_*({den})^p_,x]'
    m = 't^(m/2)*' if monomial else ''
    poly = '+'.join(a + (f'*t^{i}' if i > 1 else '*t' if i else '') for i, a in enumerate(coefficients))
    lower = '-2*c*d' if pure else '(b*e-2*c*d)'
    upper = 'a*e^2+c*d^2' if pure else 'a*e^2-b*d*e+c*d^2'
    def radicands(v):
        return f'e-d*e*{v}', f'c{"" if pure else "+"}{lower}*{v}+({upper})*{v}^2'
    source_quartic = 'a+c*x^4' if pure else 'a+b*x^2+c*x^4'
    source_t = 'a+c*t^2' if pure else 'a+b*t+c*t^2'
    left, right = radicands('x')
    residual = (f'-(e*{m}({poly})*(d+e*t)^(q+1/2)*({source_t})^(p+1/2))/'
                f'(2*Sqrt[{left}]*Sqrt[{right}])')
    left, right = radicands('u')
    result = f'''With[{{u = 1/(d+e*x^2), t = (1-d*x)/(e*x)}},
    With[{{v = {left}, w = {right}}},
      ConditionalExpression[
        (Sqrt[v]*Sqrt[w]/(e^2*u^2*x*Sqrt[d+e*x^2]*Sqrt[{source_quartic}]))*
          Subst[Int[{residual},x],x,u],
        Unequal[x,0] && Unequal[v,0] && Less[Abs[Arg[v]],Pi] &&
        Unequal[w,0] && Less[Abs[Arg[w]],Pi]]]]'''
    params = list('acde' if pure else 'abcde') + list(coefficients) + ['p', 'q'] + (['m'] if monomial else [])
    discr = '-4*a*c' if pure else 'b^2-4*a*c'
    common = 'a+c*(d/e)^2' if pure else 'a-b*d/e+c*(d/e)^2'
    selectors = ('FreeQ[{' + ','.join(params) + '},x] && NeQ[a*c*d*e,0] && '
                 f'NeQ[{discr},0] && NeQ[{common},0] && IntegerQ[q+1/2] && IntegerQ[p+1/2]'
                 + (' && IntegerQ[m/2]' if monomial else ''))
    modes = f'{str(pure).lower()} {str(monomial).lower()} {degree}'
    start = f'split_reciprocal_{section}_{variant.removesuffix("Reciprocal").lower()}'
    statements = {domain: (RECIPROCAL_NS + start + '_holds_' + domain,
                           f': SplitReciprocalStatement PowerExtension.{domain} {guard} {modes}')
                  for domain, guard in [('real', '(0 < ·)'), ('complex', '(· ∈ Complex.slitPlane)')]}
    return ConditionalForm(pattern, result, selectors, statements, RECIPROCAL_DEFINITIONS)


def conditional(rule):
    prefix = 'rubiExtension01_02_02_'
    if not rule.name.startswith(prefix):
        return None
    section, name = rule.name[len(prefix):len(prefix)+2], rule.name[len(prefix)+2:]
    if section == '07' and name in VARIANTS:
        return symbolic_form(name)
    if name in RECIPROCAL_VARIANTS.get(section, {}):
        return reciprocal_form(section, name)
    return None


FORM = RecordForm(pattern_domain=False, constructor_fields=True, conditional=conditional)

# These are the proposition and expression definitions the written form uses.
# The root and terminal lemmas may change without changing that contract.
DEFINITIONS = {
    NS + 'quarticDiscriminant': ''' (a b c : K) : K := b^2-4*a*c''',
    NS + 'quarticRoot': ''' (b c delta : K) : K := (-b+delta)/(2*c)''',
    NS + 'RealQuarticSymbolicStatement': ''' (pure linear : Bool) : Prop :=
  ∀ (A B C a b c d e q x : ℝ),
  let b := if pure then 0 else b
  let C := if linear then 0 else C
  0 < d → a ≠ 0 → c ≠ 0 → 0 < quarticDiscriminant a b c →
  (¬ ∃ n : ℤ, 2*q = n) →
  let delta := Real.sqrt (quarticDiscriminant a b c)
  let r := quarticRoot b c delta
  let s := quarticRoot b c (-delta)
  (-e/d)*x^2 < 1 → x^2 ≠ r → x^2 ≠ s →
  (¬ DormantPole A B C r s → r⁻¹*x^2 < 1) → (¬ DormantPole A B C s r → s⁻¹*x^2 < 1) →
  HasDerivAt (symbolicQuarticPrimitive A B C r s (d^q/c^2)
    (fun z n => realTerm (-e/d) z⁻¹ q n))
    (poleWeight A B C (x^2) * (d+e*x^2)^q / (poleWeight a b c (x^2))^2) x''',
    NS + 'ComplexQuarticSymbolicStatement': ''' (pure linear : Bool) : Prop :=
  ∀ (A B C a b c e q x : ℂ) (d : ℝ),
  let b := if pure then 0 else b
  let C := if linear then 0 else C
  0 < d → a ≠ 0 → c ≠ 0 → quarticDiscriminant a b c ≠ 0 →
  (¬ ∃ n : ℤ, 2*q = n) →
  let delta := ComplexFunctions.sqrt (quarticDiscriminant a b c)
  let r := quarticRoot b c delta
  let s := quarticRoot b c (-delta)
  1-(-e/(d : ℂ))*x^2 ∈ Complex.slitPlane →
  x^2 ≠ r → x^2 ≠ s →
  (¬ DormantPole A B C r s → 1-r⁻¹*x^2 ∈ Complex.slitPlane) →
  (¬ DormantPole A B C s r → 1-s⁻¹*x^2 ∈ Complex.slitPlane) →
  HasDerivAt (symbolicQuarticPrimitive A B C r s ((d : ℂ)^q/c^2)
    (fun z n => complexTerm (-e/(d : ℂ)) z⁻¹ q n))
    (poleWeight A B C (x^2) * ((d : ℂ)+e*x^2)^q / (poleWeight a b c (x^2))^2) x''',
    NS + 'DormantPole': ''' (A B C r s : K) : Prop :=
  simplePole A B C r s = 0 ∧ doublePole A B C r s = 0''',
    NS + 'poleWeight': ''' (A B C r : K) : K := A+B*r+C*r^2''',
    NS + 'simplePole': ''' (A B C r s : K) : K :=
  ((B+2*C*r)*(r-s)-2*poleWeight A B C r)/(r-s)^3/(-r)''',
    NS + 'doublePole': ''' (A B C r s : K) : K := poleWeight A B C r/((r-s)^2*r^2)''',
    NS + 'symbolicQuarticPrimitive': ''' (A B C r s scale : K) (term : K → ℕ → K → K) (x : K) : K :=
  scale * (simplePole A B C r s * term r 1 x + doublePole A B C r s * term r 2 x +
    simplePole A B C s r * term s 1 x + doublePole A B C s r * term s 2 x)''',
    SYMBOLIC_NS + 'realTerm': ''' (b c q : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x * realAppellF1 (1/2) (-q) k (b*x^2) (c*x^2)''',
    SYMBOLIC_NS + 'complexTerm': ''' (b c q : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  x * appellF1 (1/2) (-q) k (b*x^2) (c*x^2)''',
}

RECIPROCAL_DEFINITIONS = {
    RECIPROCAL_NS + 'inverseSquare': ''' (d e u : K) : K := (1-d*u)/(e*u)''',
    RECIPROCAL_NS + 'rationalWeight': ''' (a b c d e : K) (w : K → K) (m j k : ℤ) (u : K) : K :=
  let t := inverseSquare d e u
  (-(t^m * w t * (linear d e t)^j * (quadratic a b c t)^k)) / (2*e)''',
    RECIPROCAL_NS + 'linearRadicand': ''' (d e u : K) : K := e*(1-d*u)''',
    RECIPROCAL_NS + 'quadraticRadicand': ''' (a b c d e u : K) : K :=
  c+(b*e-2*c*d)*u+(a*e^2-b*d*e+c*d^2)*u^2''',
    RECIPROCAL_NS + 'splitSheet': ''' (I : FieldInterpretation K) (a b c d e u : K) : K :=
  I.root (linearRadicand d e u) 2 * I.root (quadraticRadicand a b c d e u) 2''',
    RECIPROCAL_NS + 'splitPhase': ''' (I : FieldInterpretation K) (a b c d e x : K) : K :=
  splitSheet I a b c d e (reciprocalCoordinate d e x) / (e^2 * reciprocalSheet I a b c d e x)''',
    RECIPROCAL_NS + 'polynomialWeight': ''' (degree : ℕ) (A B C E t : K) : K :=
  A+B*t+(if degree < 2 then 0 else C*t^2)+(if degree < 3 then 0 else E*t^3)''',
    RECIPROCAL_NS + 'SplitReciprocalStatement': ''' (P : PowerExtension I) (Off : K → Prop) (pure monomial : Bool) (degree : ℕ) : Prop :=
  ∀ (A B C E a b c d e x : K) (M j k : ℤ),
    let b := if pure then 0 else b
    let m := if monomial then M else 0
    let w := polynomialWeight degree A B C E
    a*c*d*e ≠ 0 → b^2-4*a*c ≠ 0 → quadratic a b c (-d/e) ≠ 0 →
    P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)) →
    P.powDefined (quadratic a b c (x^2)) (2⁻¹ + ((k-1 : ℤ) : K)) →
    x ≠ 0 → Off (linearRadicand d e (reciprocalCoordinate d e x)) →
    Off (quadraticRadicand a b c d e (reciprocalCoordinate d e x)) →
    ∀ G : K → K,
      HasDerivAt G (e^2 * rationalWeight a b c d e w m j k (reciprocalCoordinate d e x) /
        splitSheet I a b c d e (reciprocalCoordinate d e x)) (reciprocalCoordinate d e x) →
      HasDerivAt (fun v => splitPhase I a b c d e v * G (reciprocalCoordinate d e v))
        (poweredSource P a b c d e w m j k x) x''',
    NS + 'reciprocalCoordinate': ''' (d e x : K) : K := (linear d e (x ^ 2))⁻¹''',
    NS + 'reciprocalSheet': ''' (I : FieldInterpretation K) (a b c d e x : K) : K :=
  reciprocalCoordinate d e x ^ 2 * sheet x (I.root (linear d e (x ^ 2)) 2)
    (I.root (quadratic a b c (x ^ 2)) 2)''',
    NS + 'poweredSource': ''' (P : PowerExtension I) (a b c d e : K) (w : K → K) (m j k : ℤ) (x : K) : K :=
  x ^ (2 * m) * w (x ^ 2) * P.pow (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)) *
    P.pow (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K))''',
    NS + 'linear': ''' (d e t : K) : K := d + e * t''',
    NS + 'quadratic': ''' (a b c t : K) : K := a + b * t + c * t ^ 2''',
    NS + 'sheet': ''' (x r s : K) : K := x * r * s\n\nomit [CharZero K] in''',
}
