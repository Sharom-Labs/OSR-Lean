"""Typed translation for the complex finite-harmonic downvalue."""
from rubi_restated import term

ID = 'integration.rubiExtension04_07ExpandDifferentSlopeHarmonics'
PROPOSITION = 'DifferentSlopeHarmonics'


def check_rubi(rule):
    """Closed head sets and the finite Table have no scalar core encoding."""
    f = 'F_[a_.+b_.*x_]^m_.'
    g = 'G_[c_.+d_.*x_]^n_.'
    frequency = 'I*(m-2*j)'
    expected = (
        f'Int[u_.*{f}*{g},x]',
        f'''With[{{q=Switch[F,Sin,-1,Cos,1],k=Switch[F,Sin,I,Cos,1]}},
          u/(2*k)^m*Total[Table[Binomial[m,j]*q^j*E^({frequency}*a)*
            Int[E^({frequency}*b*x)*G[c+d*x]^n,x],{{j,0,m}}]]]''',
        'FreeQ[{u,a,b,c,d,m,n},x] && MemberQ[{Sin,Cos},F] && MemberQ[{Sec,Csc,Tan,Cot},G] && '
        'IGtQ[m,0] && IGtQ[n,0] && NeQ[b,0] && NeQ[d,0] && NeQ[d,b] && NeQ[d,-b]')
    if (rule.pattern, rule.result, rule.guards) != tuple(map(term, expected)):
        raise ValueError(f'{rule.id}: differs from the complex harmonic schema')


DEFINITIONS = {
    'harmonicSign': '(sine : Bool) : ℂ := if sine then -1 else 1',
    'harmonicUnit': '(sine : Bool) : ℂ := if sine then I else 1',
    'harmonicNumerator': '(sine : Bool) (z : ℂ) : ℂ := if sine then Complex.sin z else Complex.cos z',
    'harmonicRate': '(m j : ℕ) : ℂ := I * ((m : ℂ) - 2 * j)',
    PROPOSITION: ''': Prop :=
  ∀ (sine : Bool) (g : AngleHead) (u a b c d x : ℂ) (m n : ℕ) (J : ℕ → ℂ → ℂ),
    (g = .sec ∨ g = .csc ∨ g = .tan ∨ g = .cot) → 0 < m → 0 < n →
    b ≠ 0 → d ≠ 0 → d ≠ b → d ≠ -b → circularComplex.HeadRegular g (c+d*x) →
    (∀ j ∈ range (m+1), HasDerivAt (J j)
      (Complex.exp (harmonicRate m j*b*x) * circularComplex.head g (c+d*x)^n) x) →
    HasDerivAt (fun t => u/(2*harmonicUnit sine)^m *
      ∑ j ∈ range (m+1), (m.choose j : ℂ) * harmonicSign sine^j *
        Complex.exp (harmonicRate m j*a) * J j t)
      (u * harmonicNumerator sine (a+b*x)^m * circularComplex.head g (c+d*x)^n) x''',
}
