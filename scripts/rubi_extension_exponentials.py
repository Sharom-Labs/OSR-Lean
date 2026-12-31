"""Read the exponential downvalues as instances of the typed Lean kernels.

A negative chart selector remains a syntactic `Not` of the actual selector:
`Not[LtQ[…]]` is not a greater-or-equal test on a complex argument. Branch
selection is separate from the local power and Gauss/Appell domains in Lean.
"""
import re

from rubi_restated import term
from rubi_extension_exponential_statements import DEFINITIONS, SIGNATURES

SECTIONS = {'2.3.m': '02_03', '4.7.m': '04_07', '6.7.m': '06_07'}
NS = 'OSR.RubiExtension.Exponentials.'
V = 'd+e*x'
VP = 'd_.+e_.*x_'
R = 'Coeff[ex,x,1]*Log[F]'


def rule_parts(body, result, guards, weight='F_^ex_'):
    return f'Int[{weight}*{body},x]', result, guards


def sum_modes(hyper, negative, rate_one=False, matched=False):
    sine, cosine = ('Sinh', 'Cosh') if hyper else ('Sin', 'Cos')
    v, vp = ('a+b*x', 'a_.+b_.*x_') if matched else (V, VP)
    A, B = ('g+f', 'g-f') if hyper else ('g-I*f', 'g+I*f')
    a, b = (B, A) if negative else (A, B)
    k = ('-' if negative else '') + ('' if hyper else 'I*')
    u, e = f'{k}({v})', (k+'e')
    if matched:
        e = '-b' if negative else 'b'
    q = 'z' if matched else 'q'
    arg = f'-(({b})/({a}))*Exp[-2*({u})]'
    L = f'({f"g*{cosine}[{v}]+f*{sine}[{v}]"})^n'
    pattern = f'(g_.*{cosine}[{vp}]+f_.*{sine}[{vp}])^n_'
    if matched:
        beta = '(1-n)/2' if negative else '-(n+1)/2'
        w = f'Exp[{v}]'
        guard = f'FreeQ[{{a,b,f,g,n}},x] && NeQ[b,0] && NeQ[{a},0] && Not[IntegerQ[n]]'
        if not negative:
            guard += f' && Not[GtQ[{B},0] && LtQ[{A},0]]'
        wpat = f'E^({vp})'
        denom = '(2*b)' if negative else '(-2*b)'
        cond = ''
        kernel = 'matched_hyperbolic_sum_antiderivative'
    else:
        w, wpat = 'F^ex', 'F_^ex_'
        beta = f'({R}+n*({e}))/(-2*({e}))'
        guard = 'LinearQ[ex,x] && FreeQ[{F,d,e,f,g,n},x] && NeQ[F,0] && NeQ[e,0]'
        denom = f'(-2*({e}))'
        if rate_one:
            nextra = f'NeQ[{a},0] && NeQ[{b},0] && EqQ[{R}+(n+2)*({e}),0]'
            return rule_parts(pattern,
                f'With[{{q={arg}}},-({w}*{L}/(q*(1-q)^n))*(1-q)^(n+1)/({denom}*(n+1))]',
                guard + ' && NeQ[n,-1] && Not[IGtQ[n,0]] && ' + nextra), 'signed_sum_rate_one'
        guard += f' && Not[IGtQ[n,0]] && NeQ[{A},0] && NeQ[{B},0]'
        cond = True
        kernel = 'stated_sum'
    formula = f'({L}/(Exp[n*u]*(1-{q})^n))*({w}*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,{q}]/({denom}*beta))'
    if cond:
        cond = 'Not[ILtQ[beta,1]]'
        if hyper and not negative:
            cond += f' && Not[GtQ[{B},0] && LtQ[{A},0] && Not[ILtQ[({R}+n*(-e))/(-2*(-e)),1]]]'
        formula = f'Condition[{formula},{cond}]'
    return rule_parts(pattern, f'With[{{u={u},{q}={arg},beta={beta}}},{formula}]', guard, wpat), kernel


def product_modes(hyper, negative, kind, reciprocal):
    sine, cosine = ('Sinh', 'Cosh') if hyper else ('Sin', 'Cos')
    equal = kind == 'EqualAngle'
    rs = reciprocal in ('Csc', 'Csch')
    rc = reciprocal in ('Sec', 'Sech')
    p, q = '(-1)' if rs else 'p', '(-1)' if rc else 'q'
    pp = f'{reciprocal}[{VP}]' if rs else f'(f_.*{sine}[{VP}])^p_' + ('' if equal else '.')
    qp = f'{reciprocal}[{VP}]' if rc else f'(g_.*{cosine}[{VP}])^q_' + ('' if equal else '.')
    s = f'{reciprocal}[{V}]' if rs else f'(f*{sine}[{V}])^p'
    c = f'{reciprocal}[{V}]' if rc else f'(g*{cosine}[{V}])^q'
    l = '(-' if negative else '('
    k = l + ('2*' if equal else '') + ('' if hyper else 'I*')
    u = f'{k}({V}))'
    e = f'{k}e)' if k not in ('(', '(-') else ('-e' if negative else 'e')
    w = p if equal else f'({p}+{q})'
    beta = f'({R}+{w}*({e}))/(-2*({e}))'
    power = f'Exp[{w}*u]*(1-z)^{p}'
    if equal:
        special = 'Hypergeometric2F1[-p,beta,beta+1,z]'
    else:
        power += f'*(1+z)^{q}'
        special = f'AppellF1[beta,-{p},-{q},beta+1,z,-z]'
    body = f'({s}*{c}/({power}))*(F^ex*Exp[{w}*u]*{special}/((-2*({e}))*beta))'
    cond = 'Not[ILtQ[beta,1]]'
    if hyper and not negative and not rs:
        if equal:
            cond += f' && Not[LtQ[f*g,0] && Not[ILtQ[({R}-2*p*e)/(4*e),1]]]'
        else:
            cond += f' && Not[LtQ[f,0] && Not[ILtQ[({R}-{w}*e)/(2*e),1]]]'
    result = f'With[{{u={u},z=Exp[-2*{u}],beta={beta}}},Condition[{body},{cond}]]'
    free = 'F,d,e' + (',f' if not rs else '') + (',g' if not rc else '') + (',p' if not rs else '') + (',q' if not rc else '')
    guard = f'LinearQ[ex,x] && FreeQ[{{{free}}},x]'
    guard += (' && EqQ[p,q]' if equal else '') + ' && NeQ[F,0] && NeQ[e,0]'
    if not equal:
        guard += f' && NeQ[{p}*{q}*({p}-{q}),0]'
    return rule_parts(f'{pp}*{qp}', result, guard), ('equal_angle' if equal else 'appell')


def angular_orders(hyper):
    heads = ('Sinh', 'Cosh', 'Tanh', 'Coth', 'Sech', 'Csch') if hyper else ('Sin', 'Cos', 'Tan', 'Cot', 'Sec', 'Csc')
    return dict(zip(heads, ((1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0)), strict=True))


def linear_order(a, b):
    out = {(-1, 0): '-p', (1, 0): 'p', (0, -1): '-q', (0, 1): 'q',
           (1, 1): 'p+q', (1, -1): 'p-q', (-1, 1): '-p+q', (-1, -1): '-p-q', (0, 0): '0'}
    return out[a, b]


def normalize(hyper, heads, reflected, equal):
    f, *g = heads
    g = g[0] if g else None
    S, C, T, U, Q, P = angular_orders(hyper)
    pattern = f'(f_.*{f}[{VP}])^p_' + (f'*(g_.*{g}[{VP}])^q_' if g else '')
    source = f'(f*{f}[{V}])^p' + (f'*(g*{g}[{V}])^q' if g else '')
    if equal:
        guard = 'LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && EqQ[p,q]'
        if (f, g) in ((S, P), (C, Q)) and not reflected:
            return rule_parts(pattern, f'{source}*Int[F^ex,x]', guard), 'normalize_scaled_reciprocals'
        if (f, g) not in ((C, T), (S, U)):
            raise ValueError('unknown equal-order angular heads')
        base = S if f == C else C
        residual = f'{base}[{V}]'
        if reflected:
            residual = f'(-{residual})' if hyper and base == C else f'{base}[-d-e*x]'
            if not hyper and base == C:
                residual = f'{base}[Pi+{V}]'
            guard += ' && LtQ[f*g,0]'
        return rule_parts(pattern, f'({source}/{residual}^p)*Int[F^ex*{residual}^p,x]', guard), 'normalize_oriented_tangent_pair'
    pairs = angular_orders(hyper)
    co = pairs[g] if g else (0, 0)
    a, b = [linear_order(x, y) for x, y in zip(pairs[f], co, strict=True)]
    base = f'{S}[{V}]'
    if reflected:
        base = f'(-{base})'
    result = f'With[{{normalized={base}^({a})*{C}[{V}]^({b})}},({source}/normalized)*Int[F^ex*normalized,x]]'
    free = 'F,d,e,f,p' + (',g,q' if g else '')
    guard = f'LinearQ[ex,x] && FreeQ[{{{free}}},x]'
    if (f,g) in ((S,U),(S,P),(C,T),(C,Q)):
        guard += ' && NeQ[p,q]'
    if hyper and not (f == C and g == Q) and a != '0':
        var = 'g' if f in (C,Q) else 'f'
        guard += ' && ' + (f'LtQ[{var},0]' if reflected else f'Not[LtQ[{var},0]]')
    elif reflected:
        raise ValueError('no reflected chart for these angular heads')
    return rule_parts(pattern, result, guard), 'normalize_two_angle_orders' if g else 'normalize_single_angle_order'


def linear_mode(hyper, odd):
    sn, cs = ('Sinh', 'Cosh') if hyper else ('Sin', 'Cos')
    src, lin = (cs, sn) if odd else (sn, cs)
    u = f'({V})' if hyper else f'I*({V})'
    res = lambda sign: f'Int[Exp[ex*Log[F]{sign}{u}]*(f*{src}[{V}])^p,x]'
    scale = '(2*I)' if odd and not hyper else '2'
    result = f'g/{scale}*({res("+")}{"-" if odd else "+"}{res("-")})'
    return rule_parts(f'(f_.*{src}[{VP}])^p_*g_.*{lin}[{VP}]', result,
                      'LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p},x] && NeQ[F,0]'), 'normalize_linear_angle_modes'


def schema(rule):
    stem = SECTIONS.get(rule.path.name)
    if not stem or not rule.name.startswith(prefix := f'rubiExtension{stem}'):
        return None
    name = rule.name.removeprefix(prefix)
    neg = name.endswith('NegativeMode')
    if stem == '02_03' and name in ('MatchedHyperbolicSumPositiveMode', 'MatchedHyperbolicSumNegativeMode'):
        return sum_modes(True, neg, matched=True)
    hyper = stem == '06_07'
    family = 'Hyperbolic' if hyper else 'Trig'
    if name in (family+'Sum'+mode for mode in ('PositiveMode', 'NegativeMode', 'RateOnePositiveMode', 'RateOneNegativeMode')):
        return sum_modes(hyper, neg, 'RateOne' in name)
    match = re.fullmatch(f'{family}(EqualAngle|Appell)(Csc|Csch|Sec|Sech)?(PositiveMode|NegativeMode)', name)
    if match and (not match[2] or match[1] == 'Appell' and match[2] in tuple(angular_orders(hyper))[4:]):
        return product_modes(hyper, neg, match[1], match[2])
    if name.startswith('NormalizeLinear') and name[15:] in tuple(angular_orders(hyper))[:2]:
        return linear_mode(hyper, name[15:] == next(iter(angular_orders(hyper))))
    route = {'NormalizeSinCscToReciprocal': ('Sin', 'Csc'),
             'NormalizeCosSecToReciprocal': ('Cos', 'Sec')}
    if stem == '04_07' and name in route:
        primary, reciprocal = route[name]
        pattern = f'(f_.*{primary}[{VP}])^p_*(g_.*{reciprocal}[{VP}])^q_'
        source = f'(f*{primary}[{V}])^p*(g*{reciprocal}[{V}])^q'
        result = (f'With[{{normalized={reciprocal}[{V}]^(q-p),rate={R}}},'
                  f'(F^ex*{source}/(Exp[rate*x]*normalized))*Int[Exp[rate*x]*normalized,x]]')
        guards = 'LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p,q},x] && NeQ[F,0] && NeQ[e,0] && IGtQ[q-p,0]'
        return rule_parts(pattern, result, guards), 'normalize_to_reciprocal_chart'
    reflected = name.endswith('Reflected')
    match = re.fullmatch(r'Normalize(Equal)?([A-Z][a-z]+)([A-Z][a-z]+)?', name.removesuffix('Reflected'))
    if match and all(h in angular_orders(hyper) for h in (match[2], match[3]) if h):
        return normalize(hyper, [h for h in (match[2], match[3]) if h], reflected, bool(match[1]))
    return None


def rubi_tree(t):
    """Only associative arithmetic and a closed integer coefficient are normalized."""
    if not isinstance(t, list):
        return t
    head, *args = t
    args = [rubi_tree(a) for a in args]
    if head in ('Add', 'Multiply'):
        args = [a for u in args for a in (u[1:] if isinstance(u, tuple) and u[0] == head else (u,))]
        if head == 'Multiply':
            sign = 1
            others = []
            for a in args:
                if isinstance(a, int):
                    sign *= a
                else:
                    others.append(a)
            args = others + ([sign] if sign != 1 or not others else [])
            if len(args) == 1:
                return args[0]
        return (head, *sorted(args, key=repr))
    return (head, *args)


def check_rubi(rule):
    match = schema(rule)
    if match is None:
        raise ValueError(f'{rule.id}: no typed exponential schema')
    expected, kernel = match
    for label, actual, want in zip(('pattern', 'result', 'guards'), (rule.pattern, rule.result, rule.guards), expected, strict=True):
        if rubi_tree(actual) != rubi_tree(term(want)):
            raise ValueError(f'{rule.id}: {label} differs from the exponential schema (expected {want})')
    return kernel


def theorem(rule, kernel, domain):
    hyper = rule.path.name == '6.7.m'
    if kernel in ('equal_angle','appell'):
        if domain == 'real' and not hyper:
            return None
        return NS + (('hyperbolic_' if hyper else 'trig_')+kernel+'_holds_'+domain)
    if kernel in ('signed_sum_rate_one', 'normalize_linear_angle_modes') and not hyper and domain == 'real':
        return None
    if kernel == 'stated_sum':
        if domain == 'real' and not hyper:
            return None
        return NS + rule.name + '_holds_' + domain
    return NS + kernel
