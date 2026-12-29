"""Compare exported metavariable roles, including reordered sums and products.

Only neutral elements, association and commutation are used here. Factoring a
power, cancelling a factor, or equating two terms only at x is not a match.
"""
from functools import reduce
from itertools import combinations

from range_conditions import inst, key
from range_statements import Unsupported
from range_values import Function, NoValue, freeze, value, variables


AC = ('mul', 'add')
NEUTRAL = {'mul': ('int', 1), 'add': ('int', 0)}


def normal(e):
    if not isinstance(e, (tuple, list)) or not e:
        return e
    e = tuple(normal(a) for a in e)
    if e[0] == 'app2' and e[1] in AC:
        op = e[1]
        arms = [a for b in e[2:] for a in (b[2:] if b[:2] == ('app2', op) else (b,))
                if a != NEUTRAL[op]]
        return ('app2', op, *arms) if len(arms) > 1 else next(iter(arms), NEUTRAL[op])
    return e


def specialize(e, x, env, fs):
    """Expose a concrete chart's function bodies and exact neutral coefficients.

    Dropping a zero factor only preserves values on the original chart's
    domain. Use this after verifying a source neighborhood and only as a
    positive match, not to infer a variant's exclusion.
    """
    e = inst(e, fs, total_vars={x})

    def visit(e):
        if not isinstance(e, tuple) or not e:
            return e
        if e[0] == 'var' and e[1] != x and e[1] in env.get(None, ()):
            z = env[e[1]]
            if z == 0 or z == 1:
                return ('int', int(z.real))
        e = tuple(map(visit, e))
        if e[:2] == ('app2', 'mul') and ('int', 0) in e[2:]:
            return ('int', 0)
        if e[0] == 'pow' and e[2] == ('int', 1):
            return e[1]
        return e

    return visit(e)


def guarded_roles(body, x, conditions, env, fs, real, point):
    """Expose the scalar and denominator of a checked constant quotient.

    Use only for positive coverage. The substitution relates the terms on
    the quotient's open domain; it cannot exclude any other chart.
    """
    body = freeze(body)
    changes = {}
    scalars = {}
    for c in map(freeze, conditions):
        if c[:2] != ('pred', 'audit#RationalConstant') or c[2] != x or len(c[3]) != 1:
            continue
        ratio, = c[3]
        if ratio[:2] != ('app2', 'mul') or ratio[3][0] != 'pow' or ratio[3][2] != ('int', -1):
            continue
        top, bottom = ratio[2], ratio[3][1]
        try:
            if value(bottom, env | {x: point}, real, fs, {x}) == 0:
                continue
            k = value(('bind', 'audit#ConstantValue', x, (ratio,), ()), env, real, fs)
        except (NoValue, Unsupported, ValueError, ZeroDivisionError):
            continue
        name = f'<written-quotient-{len(scalars)}>'
        scalars[name] = k
        changes[top] = ('app2', 'mul', ('var', name), bottom)

    def replace(e):
        if not isinstance(e, tuple) or not e:
            return e
        return changes.get(e) or tuple(replace(a) for a in e)

    return (x, replace(body)), env | scalars


def rational_roles(body, x, fs):
    """Expose a concrete wildcard as numerator and reciprocal-denominator roles.

    This is not a rational simplifier: it neither cancels factors nor moves
    them across binders. The exported polynomial guards still have to pass.
    """
    at = ('var', x)
    exposed = {}

    def chart(e):
        if not isinstance(e, tuple) or not e:
            return e
        if e[0] == 'fn' and e[2] == (at,):
            f = fs.get(e[1])
            if isinstance(f, Function):
                b = inst(e, fs, total_vars={x})
            elif f in (-2, -1, 0, 1, 2):
                b = ('int', int(f))
            else:
                return e
            if b[:2] == ('app2', 'div'):
                p, q = b[2:]
            elif b[:2] == ('app2', 'mul') and b[3][0] == 'pow' and b[3][2] == ('int', -1):
                p, q = b[2], b[3][1]
            else:
                p, q = b, ('int', 1)
            a, c = (f'<rational-{role}:{e[1]}>' for role in ('numerator', 'denominator'))
            exposed.update({a: Function(x, p), c: Function(x, q)})
            return ('app2', 'mul', ('fn', a, (at,)), ('pow', ('fn', c, (at,)), ('int', -1)))
        return tuple(chart(a) for a in e)

    new = chart(freeze(body))
    return (new, fs | exposed) if exposed else (body, fs)


def maps(origin, variant, env, fs, real, independent, *, max_matches=512):
    """Yield the actual captures relating two patterns, not guesses by spelling."""
    x, origin = origin
    y, variant = variant
    attempts = 0

    def bind(captures, name, expr):
        if name not in captures:
            yield captures | {name: expr}
        elif key(captures[name]) == key(expr):
            yield captures

    def ordered(a, b, c, fsmap):
        if not b:
            yield c, fsmap
            return
        for d, fm in match(a[0], b[0], c, fsmap):
            yield from ordered(a[1:], b[1:], d, fm)

    def binary(e):
        if e[:2] in (('app2', 'mul'), ('app2', 'add')):
            return reduce(lambda a, b: (*e[:2], a, b), map(binary, e[2:]))
        if isinstance(e, tuple):
            return tuple(binary(a) if isinstance(a, tuple) and a else a for a in e)
        return e

    def unordered(a, b, c, fsmap, op):
        if not b:
            if not a:
                yield c, fsmap
            return
        want = b[0]
        if len(b) == 1 and want[0] == 'var' and want != ('var', y):
            # The last scalar must consume exactly the remaining arms.
            if all(x not in variables(arm) for arm in a):
                expr = binary(a[0] if len(a) == 1 else ('app2', op, *a)) if a else NEUTRAL[op]
                yield from match(expr, want, c, fsmap)
            return
        if want[0] == 'var' and want != ('var', y):
            # A scalar capture may represent several constant summands or
            # factors. It cannot swallow x-dependent pieces of the source.
            eligible = [i for i, arm in enumerate(a) if x not in variables(arm)]
            fixed = sum(arm[0] != 'var' or arm == ('var', y) for arm in b[1:])
            max_take = min(len(eligible), len(a) - fixed)
            sizes = [n for n in (1, 0, *range(2, max_take + 1)) if n <= max_take]
            for n in sizes:
                for indices in combinations(eligible, n):
                    parts = tuple(a[i] for i in indices)
                    captured = binary(('app2', op, *parts)) if parts else NEUTRAL[op]
                    rest = tuple(arm for i, arm in enumerate(a) if i not in indices)
                    for d, fm in match(captured, want, c, fsmap):
                        yield from unordered(rest, b[1:], d, fm, op)
        else:
            for i, u in enumerate(a):
                for d, fm in match(u, want, c, fsmap):
                    yield from unordered(a[:i] + a[i+1:], b[1:], d, fm, op)

    def val(e):
        if x in variables(e):
            raise NoValue('depends on the integration variable')
        return value(binary(e), env, real, fs)

    def literal(a, b):
        try:
            return val(a) == val(b)
        except (NoValue, Unsupported):
            return False

    def match(a, b, c, fsmap):
        nonlocal attempts
        attempts += 1
        if attempts > max_matches:
            raise Unsupported(f'exported pattern correspondence exceeded the {max_matches}-match budget')
        if b == ('var', y):
            if a == ('var', x):
                yield c, fsmap
            return
        if b[0] == 'var':
            if x not in variables(a):
                yield from ((d, fsmap) for d in bind(c, b[1], binary(a)))
            return
        if b[0] == 'fn':
            if a[0] == 'fn' and len(a[2]) == len(b[2]):
                if b[1] not in independent or (a[1] in fs and not (
                        isinstance(fs[a[1]], Function) and fs[a[1]].x in variables(fs[a[1]].body))):
                    direct = (a[1], False)
                    if fsmap.get(b[1], direct) == direct:
                        yield from ordered(a[2], b[2], c, fsmap | {b[1]: direct})
            if a[0] == 'app1' and len(b[2]) == 1 and b[1] not in independent:
                arg = '<argument>'
                m = (Function(arg, ('app1', a[1], ('var', arg))), False)
                if fsmap.get(b[1], m) == m:
                    yield from ordered(a[2:], b[2], c, fsmap | {b[1]: m})
            if b[2] == (('var', y),):
                if a[0] == 'var' and a[1] != x:
                    m = (a[1], True)
                else:
                    term = inst(binary(a), fs)
                    if b[1] in independent and x in variables(term):
                        return
                    m = (Function(x, term), False)
                if fsmap.get(b[1], m) == m:
                    yield c, fsmap | {b[1]: m}
            return
        if a[0] != b[0]:
            if b[0] in ('int', 'const') and literal(a, b):
                yield c, fsmap
            return
        if b[0] == 'app2' and a[1] == b[1] and b[1] in AC:
            # Match fixed-shape operands first to avoid factorial permutations.
            want = sorted(b[2:], key=lambda arm: arm[0] == 'var')
            yield from unordered(a[2:], want, c, fsmap, b[1])
        elif b[0] in ('app1', 'app2') and a[1] == b[1]:
            yield from ordered(a[2:], b[2:], c, fsmap)
        elif b[0] == 'pow':
            yield from ordered(a[1:], b[1:], c, fsmap)
        elif b[0] == 'head' and a[1] == b[1] and len(a[2]) == len(b[2]):
            yield from ordered(a[2], b[2], c, fsmap)
        elif (b[:2] == ('bind', 'calculus1#diff') and a[:2] == b[:2] and
              a[2] == x and b[2] == y and a[4] == (('var', x),) and b[4] == (('var', y),)):
            yield from ordered(a[3], b[3], c, fsmap)
        elif a == b:
            yield c, fsmap
        elif b[0] in ('int', 'const') and literal(a, b):
            yield c, fsmap

    yield from match(normal(origin), normal(variant), {}, {})
