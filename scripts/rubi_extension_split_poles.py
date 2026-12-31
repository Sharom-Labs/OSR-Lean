"""Typed translation of the partial fractions of two poles of one speed, all coefficients at once.

The number of integrals depends on the two orders, and each integral has its own coefficient, a
finite sum. The Lean statement has the same two sums over the order `j` of the pole.
"""
from rubi_restated import term


def poles(prefactor, power, order, other, ratio, denominator, odd):
    """The sum over the poles of one denominator, of order `order`, beside one of order `other`."""
    k = f'k={order}-j-2*l'
    summand = (f'Binomial[{other}+k-1,k]*If[EqQ[k,0],1,{ratio}^k]*'
               f'Binomial[IntPart[({other}+k+1)/2]+l-1,l]')
    return (f'Total[Table[{prefactor}^{power}*Sum[With[{{{k}}},{summand}],{{l,0,IntPart[({order}-j)/2]}}]*\n'
            f'      Int[u*If[OddQ[r+s-j],{odd},1]*{denominator}^(-j),x],{{j,1,{order}}}]]')


class Schema:
    """One downvalue: heads of the two denominators, `p` and `q`, and the theorem's proposition."""

    def __init__(self, name, first, second, p, q, statement):
        self.ID = 'integration.rubiExtension04_07' + name
        self.pattern = f'Int[u_.*{first}[a_.+b_.*x_]^m_.*{second}[c_.+d_.*x_]^n_.,x]'
        derivative = {'Sin': 'Cos[{}+b*x]', 'Cos': '(-Sin[{}+b*x])'}
        self.result = (f'With[{{r=-m,s=-n,p={p},q={q}}},\n    '
                       + poles('(-1/p)', 's', 'r', 's', 'q', f'{first}[a+b*x]', derivative[first].format('a'))
                       + ' +\n    '
                       + poles('(1/p)', 'r', 's', 'r', '(-q)', f'{second}[c+b*x]', derivative[second].format('c'))
                       + ']')
        nonzero = 'Sin' if first == second else 'Cos'
        self.guards = ('FreeQ[{a,b,c,d,m,n},x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && '
                       f'NeQ[{nonzero}[a-c],0]')
        self.statement = statement

    def check_rubi(self, rule):
        for label, actual, want in zip(('pattern', 'result', 'selectors'), (rule.pattern, rule.result, rule.guards),
                                       (self.pattern, self.result, self.guards), strict=True):
            if actual != term(want):
                raise ValueError(f'{rule.id}: {label} differs from the split of two poles')

    def proposition(self, domain):
        return f'{self.statement} circular{domain.title()}'

    DEFINITIONS = {}


SCHEMAS = (
    Schema('SplitSinesAtOnce', 'Sin', 'Sin', 'Sin[a-c]', 'Cot[a-c]', 'SinesStatement'),
    Schema('SplitCosinesAtOnce', 'Cos', 'Cos', 'Sin[a-c]', 'Cot[a-c]', 'CosinesStatement'),
    Schema('SplitSineCosineAtOnce', 'Sin', 'Cos', '-Cos[a-c]', '-Tan[a-c]', 'SineCosineStatement'),
)

Schema.DEFINITIONS = {
    'PartialFractions.coefficientTerm': '''(κ ρ : K) (s k l : ℕ) : K :=
  ((s+k-1).choose k : K) * ρ^k * ((s+k+1)/2+l-1).choose l * κ^l''',
    'PartialFractions.coefficient': '''(κ ρ : K) (s n : ℕ) : K :=
  ∑ l ∈ range (n/2+1), coefficientTerm κ ρ s (n-2*l) l''',
    'SplitDenominators.poleCoefficient': '''(π ρ : K) (r s j : ℕ) : K := π^s * coefficient 1 ρ s (r-j)''',
    'SplitDenominators.poleIntegrand': '''(U S X : K) (r s j : ℕ) : K := U * X^((r+s-j)%2) * S^(-(j : ℤ))''',
    'SplitDenominators.Splits': '''(S T X Y U : K → K) (p ρ : K) : Prop :=
  ∀ (x : K) (r s : ℕ) (F G : ℕ → K → K), 0 < r → 0 < s → S x ≠ 0 → T x ≠ 0 →
    (∀ j ∈ Icc 1 r, HasDerivAt (F j) (poleIntegrand (U x) (S x) (X x) r s j) x) →
    (∀ j ∈ Icc 1 s, HasDerivAt (G j) (poleIntegrand (U x) (T x) (Y x) s r j) x) →
    HasDerivAt (fun t => ∑ j ∈ Icc 1 r, poleCoefficient (-p⁻¹) ρ r s j * F j t +
      ∑ j ∈ Icc 1 s, poleCoefficient p⁻¹ (-ρ) s r j * G j t)
      (U x * S x ^ (-(r : ℤ)) * T x ^ (-(s : ℤ))) x''',
    'SplitDenominators.SinesStatement': '''(P : AnglePair K) : Prop :=
  ∀ (a b c : K) (U : K → K), P.S (a-c) ≠ 0 →
    Splits (fun x => P.S (a+b*x)) (fun x => P.S (c+b*x)) (fun x => P.C (a+b*x)) (fun x => P.C (c+b*x)) U
      (P.S (a-c)) (P.C (a-c) * (P.S (a-c))⁻¹)''',
    'SplitDenominators.CosinesStatement': '''(P : AnglePair K) : Prop :=
  ∀ (a b c : K) (U : K → K), P.S (a-c) ≠ 0 →
    Splits (fun x => P.C (a+b*x)) (fun x => P.C (c+b*x)) (fun x => -P.S (a+b*x)) (fun x => -P.S (c+b*x)) U
      (P.S (a-c)) (P.C (a-c) * (P.S (a-c))⁻¹)''',
    'SplitDenominators.SineCosineStatement': '''(P : AnglePair K) : Prop :=
  ∀ (a b c : K) (U : K → K), P.C (a-c) ≠ 0 →
    Splits (fun x => P.S (a+b*x)) (fun x => P.C (c+b*x)) (fun x => P.C (a+b*x)) (fun x => -P.S (c+b*x)) U
      (-P.C (a-c)) (P.S (a-c) * (-P.C (a-c))⁻¹)''',
}
