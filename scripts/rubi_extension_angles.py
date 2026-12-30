"""Check the finite-head rule schema outside the core-v2 function fragment.

Closed head dispatch is not a function metavariable. Check the complete
literal rule against the finite head table and its typed Lean proposition.
"""
from __future__ import annotations

from rubi_restated import term

HEADS = {
    '04_07': ('Sin', 'Cos', 'Tan', 'Cot', 'Sec', 'Csc'),
    '06_07': ('Sinh', 'Cosh', 'Tanh', 'Coth', 'Sech', 'Csch'),
}
ORDER = ((1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0))
KINDS = ('NormalizeHeads', 'ReflectAndNormalize')


def signed(m, sign):
    return {0: '0', 1: m, -1: '-' + m}[sign]


def schema(section, kind):
    """Rubi pattern, residual and selectors corresponding to the typed schema."""
    heads = HEADS[section]
    S, C = heads[:2]
    names, extra = ('{' + ','.join(h) + '}' for h in (heads, heads[2:]))

    def switch(key, head, m, index):
        cases = ','.join(f'{h},{signed(m, o[index])}' for h, o in zip(heads, ORDER, strict=True))
        return f'{key}=Switch[{head},{cases}]'

    first, second = (switch(key, 'F', 'm', i) for i, key in enumerate('pq'))
    third, fourth = (switch(key, 'G', 'n', i) for i, key in enumerate('rs'))
    guard = f'FreeQ[{{u,a,b,c,d,m,n}},x] && MemberQ[{names},F] && MemberQ[{names},G] && IntegersQ[m,n] && NeQ[b,0]'
    reflect = kind == 'ReflectAndNormalize'
    if reflect:
        guard += ' && EqQ[d,-b]'
    else:
        guard += f' && EqQ[d,b] && NeQ[a,c] && (MemberQ[{extra},F] || MemberQ[{extra},G])'
    angle = ('-c' if reflect else 'c') + '+b*x'
    scale = '(-1)^r*' if reflect else ''
    return (f'Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol]',
            f'With[{{{first},{second},\n    {third},{fourth}}},\n'
            f'    {scale}Int[u*{S}[a+b*x]^p*{C}[a+b*x]^q*{S}[{angle}]^r*{C}[{angle}]^s,x]]', guard)


def match_schema(rule):
    """Return the schema key, or reject any drift from the proved instance."""
    for section in HEADS:
        for kind in KINDS:
            if rule.id != f'integration.rubiExtension{section}{kind}':
                continue
            lhs, rhs, guard = schema(section, kind)
            if rule.pattern != term(lhs.replace('x_Symbol', 'x')) or rule.result != term(rhs) or rule.guards != term(guard):
                raise ValueError(f'{rule.id}: differs from the proved finite-head schema')
            return section, kind
    return None


def conclusion(section, kind, domain):
    family = 'circular' if section == '04_07' else 'hyperbolic'
    mode = 'Opposite' if kind == 'ReflectAndNormalize' else 'Equal'
    return f'{mode}SlopeNormalization {family}{domain.title()}'


def lean_definitions(kind):
    """The typed translation, including the finite dispatch shared by both fields."""
    reflect = kind == 'ReflectAndNormalize'
    mode = 'Opposite' if reflect else 'Equal'
    angle = '-c+b*x' if reflect else 'c+b*x'
    guard = 'd = -b' if reflect else 'd = b → a ≠ c → (f.IsQuotient ∨ g.IsQuotient)'
    answer = '(fun t => (-1 : K) ^ (g.orders n).1 * I t)' if reflect else 'I'
    tail = '''(f : AngleHead) (m : ℤ) : ℤ × ℤ :=
  match f with
'''
    for h, (m, n) in zip(HEADS['04_07'], ORDER, strict=True):
        tail += f'  | .{h.lower()} => ({signed("m", m)},{signed("m", n)})\n'
    return {
        'AngleHead.orders': tail,
        'AngleHead.IsQuotient': ''': AngleHead → Prop
  | .sin | .cos => False
  | .tan | .cot | .sec | .csc => True''',
        f'{mode}SlopeNormalization': f'''(P : AnglePair K) : Prop :=
  ∀ (f g : AngleHead) (u a b c d x : K) (m n : ℤ) (I : K → K),
    b ≠ 0 → {guard} →
    P.HeadRegular f (a+b*x) → PowerRegular (P.head f (a+b*x)) m →
    P.HeadRegular g (c+d*x) → PowerRegular (P.head g (c+d*x)) n →
    HasDerivAt I
      (u * P.S (a+b*x) ^ (f.orders m).1 * P.C (a+b*x) ^ (f.orders m).2 *
        P.S ({angle}) ^ (g.orders n).1 * P.C ({angle}) ^ (g.orders n).2) x →
    HasDerivAt {answer} (u * P.head f (a+b*x) ^ m * P.head g (c+d*x) ^ n) x''',
    }
