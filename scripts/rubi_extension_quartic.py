"""Written chart profiles for the quartic quotient families."""
from rubi_extension_conditional import ConditionalForm
from rubi_extension_forms import RecordForm

SECTIONS = ('1.2.2.7.m', '1.2.2.8.m')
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
        ConditionalExpression[
          (d^q/c^2)*( (((B+2*{top}*r)*(r-s)-2*wr)/(r-s)^3/(-r))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/r])
                   + (wr/((r-s)^2*r^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/r])
                   + (((B+2*{top}*s)*(s-r)-2*ws)/(s-r)^3/(-s))*(x*AppellF1[1/2,-q,1,3/2,z,x^2/s])
                   + (ws/((s-r)^2*s^2))*(x*AppellF1[1/2,-q,2,3/2,z,x^2/s])),
          Unequal[1-z,0] && Less[Abs[Arg[1-z]],Pi] &&
          Unequal[1-x^2/r,0] && Less[Abs[Arg[1-x^2/r]],Pi] &&
          Unequal[1-x^2/s,0] && Less[Abs[Arg[1-x^2/s]],Pi]]]]]'''
    selectors = ('FreeQ[{' + ','.join(constants) + '},x] && GtQ[d,0] && NeQ[a,0] && NeQ[c,0] && '
                 f'NeQ[{disc},0] && Not[IntegerQ[2*q]]')
    values = f'{str(pure).lower()} {str(linear).lower()}'
    statements = {domain: (NS + stem + '_holds_' + domain, f': {kind}QuarticSymbolicStatement {values}')
                  for domain, kind in [('real', 'Real'), ('complex', 'Complex')]}
    return ConditionalForm(pattern, result, selectors, statements, DEFINITIONS)


def conditional(rule):
    name = rule.name.removeprefix('rubiExtension01_02_02_07')
    return symbolic_form(name) if name in VARIANTS else None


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
  (-e/d)*x^2 < 1 → r⁻¹*x^2 < 1 → s⁻¹*x^2 < 1 →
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
  1-r⁻¹*x^2 ∈ Complex.slitPlane → 1-s⁻¹*x^2 ∈ Complex.slitPlane →
  HasDerivAt (symbolicQuarticPrimitive A B C r s ((d : ℂ)^q/c^2)
    (fun z n => complexTerm (-e/(d : ℂ)) z⁻¹ q n))
    (poleWeight A B C (x^2) * ((d : ℂ)+e*x^2)^q / (poleWeight a b c (x^2))^2) x''',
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
