"""Typed statements of integration by parts for the dilogarithm of a function."""
from rubi_extension_conditional import ConditionalForm
from rubi_extension_forms import RecordForm

SECTIONS = ('8.8.m',)
NS = 'OSR.RubiExtension.Dilogarithm.'
PREFIX = 'rubiExtension08_08'
OFF_CUT = 'Unequal[u,0] && Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi]'
RATIONAL = ('RationalFunctionQ[u,x] && Not[FreeQ[u,x]] && '
            'LeQ[Exponent[Numerator[Together[u]],x],2] && LeQ[Exponent[Denominator[Together[u]],x],2]')
RULES = {
    'DilogarithmByParts': (
        'Int[PolyLog[2,u_],x]',
        f'ConditionalExpression[x*PolyLog[2,u] + Int[x*D[u,x]*Log[1-u]/u,x], {OFF_CUT}]',
        RATIONAL, 'dilogarithm_by_parts', 'ByPartsStatement'),
    'WeightedDilogarithmByParts': (
        'Int[(d_.+e_.*x_)^m_.*PolyLog[2,u_],x]',
        'ConditionalExpression[(d+e*x)^(m+1)/(e*(m+1))*PolyLog[2,u] + '
        '1/(e*(m+1))*Int[(d+e*x)^(m+1)*D[u,x]*Log[1-u]/u,x], '
        f'{OFF_CUT} && (GreaterEqual[m,0] || Unequal[d+e*x,0])]',
        'FreeQ[{d,e},x] && NeQ[e,0] && IntegerQ[m] && NeQ[m,-1] && ' + RATIONAL,
        'weighted_dilogarithm_by_parts', 'WeightedByPartsStatement'),
}


def conditional_form(rule):
    recipe = RULES.get(rule.name.removeprefix(PREFIX))
    if recipe is None:
        return None
    *written, theorem, statement = recipe
    return ConditionalForm(
        *written,
        {'real': (f'{NS}{theorem}_holds_real', f': {statement} (realPolyLog 2) Real.log {{w | w < 1}}'),
         'complex': (f'{NS}{theorem}_holds_complex',
                     f': {statement} (complexPolyLog 2) Complex.log polyLogPlane')},
        {NS + name: DEFINITIONS[name] for name in ('logOneSubOver', statement)})


FORM = RecordForm(conditional=conditional_form)

# The theorems fill the removable gap of the written quotient `Log[1-u]/u` at a zero of `u`.
DEFINITIONS = {
    'logOneSubOver': '''{K : Type} [Field K] (ell : K → K) (w : K) : K :=
  if w = 0 then -1 else ell (1-w)/w''',
    'ByPartsStatement': '''{K : Type} [NontriviallyNormedField K] (Li ell : K → K) (D : Set K) : Prop :=
  ∀ (u J : K → K) (x : K), DifferentiableAt K u x → u x ∈ D →
    HasDerivAt J (x * deriv u x * logOneSubOver ell (u x)) x →
    HasDerivAt (fun t => t * Li (u t) + J t) (Li (u x)) x''',
    'WeightedByPartsStatement': '''{K : Type} [NontriviallyNormedField K] (Li ell : K → K) (D : Set K) : Prop :=
  ∀ (u J : K → K) (d e x : K) (m : ℤ), e ≠ 0 → m ≠ -1 → (0 ≤ m ∨ d+e*x ≠ 0) →
    DifferentiableAt K u x → u x ∈ D →
    HasDerivAt J ((d+e*x)^(m+1) * deriv u x * logOneSubOver ell (u x)) x →
    HasDerivAt (fun t => (d+e*t)^(m+1)/(e*((m : K)+1)) * Li (u t) + 1/(e*((m : K)+1)) * J t)
      ((d+e*x)^m * Li (u x)) x''',
}
