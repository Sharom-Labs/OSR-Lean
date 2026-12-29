"""Compare exported metavariable roles, including reordered sums and products.

Only neutral elements, association and commutation are used here. Factoring a
power, cancelling a factor, or equating two terms only at x is not a match.
"""
from range_conditions import key
from range_statements import Unsupported
from range_values import NoValue, near, value, variables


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


def maps(origin, variant, env, fs, real, independent):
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

    def unordered(a, b, c, fsmap):
        if not b:
            yield c, fsmap
            return
        for i, u in enumerate(a):
            for d, fm in match(u, b[0], c, fsmap):
                yield from unordered(a[:i] + a[i+1:], b[1:], d, fm)

    def val(e):
        if x in variables(e):
            raise NoValue('depends on the integration variable')
        return value(e, env, real, fs)

    def literal(a, b):
        try:
            return near(val(a), val(b))
        except (NoValue, Unsupported):
            return False

    def match(a, b, c, fsmap):
        nonlocal attempts
        attempts += 1
        if attempts > 512:
            raise Unsupported('exported pattern correspondence exceeded the 512-match budget')
        if b == ('var', y):
            if a == ('var', x):
                yield c, fsmap
            return
        if b[0] == 'var':
            if x not in variables(a):
                yield from ((d, fsmap) for d in bind(c, b[1], a))
            return
        if b[0] == 'fn':
            if a[0] == 'fn' and len(a[2]) == len(b[2]):
                if b[1] in independent and not (a[1] in fs and not hasattr(fs[a[1]], 'body')):
                    return
                if b[1] not in fsmap or fsmap[b[1]] == (a[1], False):
                    yield from ordered(a[2], b[2], c, fsmap | {b[1]: (a[1], False)})
            elif a[0] == 'var' and a[1] != x and b[2] == (('var', y),):
                m = (a[1], True)
                if fsmap.get(b[1], m) == m:
                    yield c, fsmap | {b[1]: m}
            return
        if a[0] != b[0]:
            if b[0] in ('int', 'const') and literal(a, b):
                yield c, fsmap
            return
        if b[0] == 'app2' and a[1] == b[1] and b[1] in AC and len(a) == len(b):
            # Match fixed-shape operands first to avoid factorial permutations.
            want = sorted(b[2:], key=lambda arm: arm[0] == 'var')
            yield from unordered(a[2:], want, c, fsmap)
        elif b[0] in ('app1', 'app2') and a[1] == b[1]:
            yield from ordered(a[2:], b[2:], c, fsmap)
        elif b[0] == 'pow':
            yield from ordered(a[1:], b[1:], c, fsmap)
        elif b[0] == 'head' and a[1] == b[1] and len(a[2]) == len(b[2]):
            yield from ordered(a[2], b[2], c, fsmap)
        elif a == b:
            yield c, fsmap
        elif b[0] in ('int', 'const') and literal(a, b):
            yield c, fsmap

    yield from match(normal(origin), normal(variant), {}, {})
