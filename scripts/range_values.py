"""Numerical interpretation of the supported OSR terms (OSR/Interp, FractionalPower, Heads)."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

import mpmath as mp

from range_statements import Unsupported


class NoValue(Exception):
    """A supported primitive was outside its defined domain."""


def tol():
    return mp.mpf(10) ** -(mp.mp.dps * 3 // 5)


def near(a, b=0):
    return abs(a - b) <= tol() * (1 + abs(a) + abs(b))


def integer(z):
    return near(mp.im(z)) and near(mp.re(z), mp.nint(mp.re(z)))


def fraction(z):
    if not near(mp.im(z)):
        return None
    q = Fraction(mp.nstr(mp.re(z), mp.mp.dps)).limit_denominator(10000)
    return q if near(z, mp.mpf(q.numerator) / q.denominator) else None


def slit(z):
    return mp.re(z) > tol() or not near(mp.im(z))


def require(ok):
    if not ok:
        raise NoValue


@lru_cache(maxsize=4096)
def _vars(e):
    if not isinstance(e, tuple) or not e:
        return frozenset()
    if e[0] == 'var' and len(e) == 2:
        return frozenset([e[1]])
    if e[0] == 'bind':
        return (_vars(e[3]) - {e[2]}) | _vars(e[4])
    return frozenset.union(frozenset(), *(_vars(a) for a in e if isinstance(a, tuple)))


def freeze(e):
    return tuple(map(freeze, e)) if isinstance(e, (list, tuple)) else e


def variables(e):
    return _vars(freeze(e))


@dataclass(frozen=True)
class Function:
    """A concrete unary function instantiation, with an OSR expression as its body."""
    x: str
    body: tuple


RECIP = {'tan': mp.cos, 'sec': mp.cos, 'cot': mp.sin, 'csc': mp.sin,
         'coth': mp.sinh, 'csch': mp.sinh}
UNARY = {n: getattr(mp, n) for n in ('sin', 'cos', 'tan', 'sec', 'cot', 'csc', 'sinh', 'cosh',
                                     'tanh', 'sech', 'coth', 'csch', 'exp')}
UNARY.update(neg=lambda z: -z, abs=abs, arctan=mp.atan, arcsin=mp.asin, arccos=mp.acos,
             arctanh=mp.atanh, arcsinh=mp.asinh, arccosh=mp.acosh)


def axis(z):
    # Preserve the written boundary value when roundoff in an intermediate
    # product leaves a spurious imaginary part on a real operand.
    return mp.re(z) if near(mp.im(z)) else z


def unary(op, z, real, constant=False):
    if op in RECIP:
        require(not near(RECIP[op](z)))
    if op == 'ln':
        require(z > tol() if real else not near(z))
        return mp.log(z if real else axis(z))
    if real:
        if op in ('arcsin', 'arccos'):
            require(abs(z) <= 1)
        if op == 'arccosh':
            require(z >= 1)
        if op == 'arctanh':
            require(abs(z) < 1)
    elif constant and op in ('arctan', 'arctanh', 'arcsin', 'arccos', 'arcsinh', 'arccosh'):
        z = axis(z)
        log = lambda a: mp.log(axis(a))
        sqrt = lambda a: mp.sqrt(axis(a))
        if op in ('arctan', 'arctanh'):
            w = mp.j * z if op == 'arctan' else z
            require(not near(1 + w) and not near(1 - w))
            a = (log(1 + w) - log(1 - w)) / 2
            return -mp.j * a if op == 'arctan' else a
        if op in ('arcsin', 'arccos'):
            a = -mp.j * log(mp.j * z + sqrt(1 - z ** 2))
            return a if op == 'arcsin' else mp.pi / 2 - a
        return log(z + (sqrt(1 + z ** 2) if op == 'arcsinh' else sqrt(z - 1) * sqrt(z + 1)))
    else:
        if op in ('arcsin', 'arccos'):
            require(slit(1 - z ** 2))
        if op in ('arctan', 'arcsinh'):
            require(slit(1 + z ** 2))
        if op == 'arccosh':
            require(slit(z - 1))
        if op == 'arctanh':
            require(slit(1 + z) and slit(1 - z))
    try:
        return UNARY[op](z)
    except KeyError:
        raise Unsupported(f'unary operation {op}') from None


def elliptic(name, args, real):
    """Carlson forms in the nearest strip, with the period and Pi pole correction in OSR."""
    n, phi, m = args if name == 'EllipticPi' else (0, *args)
    far = abs(mp.re(phi)) >= mp.pi / 2
    if real:
        require(m * (1 if far else mp.sin(phi) ** 2) < 1)
        if name == 'EllipticPi':
            require(not near(1 - n * mp.sin(phi) ** 2) and not (far and near(n, 1)))
            if n > 1 and m < n:
                p = mp.sqrt((n - 1) * (1 - m / n))
                v = mp.cos(phi) * mp.sqrt(1 - m * mp.sin(phi) ** 2)
                w = p * mp.sin(phi)
                return mp.ellipf(phi, m) - mp.ellippi(m / n, phi, m) + mp.log(abs((v + w) / (v - w))) / (2 * p)
            return mp.ellippi(n, phi, m)
        return (mp.ellipe if name == 'EllipticE' else mp.ellipf)(phi, m)
    require(slit(1 - m * mp.sin(phi) ** 2))
    if name == 'EllipticPi':
        require(slit(1 - n * mp.sin(phi) ** 2))
        require(not (far and (near(n, 1) or near(m, 1) or (near(n, m) and near(mp.im(n)) and mp.re(n) > 1))))
    if name == 'EllipticF':
        require(not (far and near(m, 1)))
    if near(mp.cos(mp.re(phi))):
        raise Unsupported('elliptic amplitude on a strip seam')
    k = int(mp.nint(mp.re(phi) / mp.pi))
    w = mp.sin(phi - k * mp.pi)
    c, d = 1 - w ** 2, 1 - m * w ** 2
    f = w * mp.elliprf(c, d, 1)
    if name == 'EllipticE':
        return f - m * w ** 3 * mp.elliprd(c, d, 1) / 3 + (2 * k * mp.ellipe(m) if k else 0)
    if name == 'EllipticF':
        return f + (2 * k * mp.ellipk(m) if k else 0)
    result = f + n * w ** 3 * mp.elliprj(c, d, 1, 1 - n * w ** 2) / 3
    if not k:
        return result
    if near(mp.im(n)) and mp.re(n) > 1:
        if near(mp.im(m)) and mp.re(m) >= mp.re(n):
            raise Unsupported('EllipticPi principal value requires its limiting period')
        return result + 2 * k * (mp.ellipk(m) - mp.ellippi(m / n, m))
    return result + 2 * k * mp.ellippi(n, m)


ENTIRE = {'Erf': mp.erf, 'Erfc': mp.erfc, 'Erfi': mp.erfi, 'FresnelC': mp.fresnelc,
          'FresnelS': mp.fresnels, 'SinIntegral': mp.si, 'SinhIntegral': mp.shi}


def head(symbol, a, real):
    cd, name = symbol.split('#', 1)
    if symbol in ('complex1#i', 'nums1#i'):
        require(not real)
        return mp.j
    if symbol == 'nums1#gamma' and not a:
        return mp.euler
    if cd != 'rubi1':
        raise Unsupported(f'point head {symbol}')
    if name in ENTIRE:
        return ENTIRE[name](*a)
    if name in ('EllipticE', 'EllipticF', 'EllipticPi'):
        return elliptic(name, a, real)
    if name in ('ExpIntegralEi', 'CoshIntegral', 'CosIntegral'):
        z, = a
        require((not near(z) if name == 'ExpIntegralEi' else z > tol()) if real else slit(z))
        return (mp.ei if name == 'ExpIntegralEi' else mp.chi if name == 'CoshIntegral' else mp.ci)(z)
    if name == 'Gamma':
        s, *zs = a
        if not zs:
            require(not (integer(s) and mp.re(s) <= 0))
            return mp.gamma(s)
        z, = zs
        require((z > tol() if real else slit(z)) or (integer(s) and mp.re(s) > 0))
        return mp.gammainc(s, z)
    if name == 'Hypergeometric2F1':
        p, q, c, z = a
        # Integral reading in OSR/Heads/Hypergeometric2F1, not unrestricted continuation.
        require(any(near(c, s + 1) and not (integer(s) and mp.re(s) <= 0)
                    and (slit(1 - z) or integer(r) and mp.re(r) <= 0) for r, s in ((p, q), (q, p))))
        return mp.hyp2f1(*a)
    if name == 'AppellF1':
        p, b, c, q, u, v = a
        require(near(q, p + 1) and not (integer(p) and mp.re(p) <= 0))
        require(all(slit(1 - z) or integer(s) and mp.re(s) <= 0 for s, z in ((b, u), (c, v))))
        return mp.appellf1(*a)
    if name in ('IntPart', 'FracPart'):
        z, = a
        require(near(mp.im(z)))
        z = mp.re(z)
        k = mp.floor(z) if z >= 0 else mp.ceil(z)
        return k if name == 'IntPart' else z - k
    if name == 'ProductLog':
        z, = a
        require(mp.re(z) > -mp.exp(-1) or not near(mp.im(z)))
        return mp.lambertw(z)
    if name == 'PolyLog':
        s, z = a
        if not near(s, 2):
            raise Unsupported('PolyLog order other than 2')
        require(slit(1 - z))
        return mp.polylog(s, z)
    raise Unsupported(f'point head {symbol}')


def value(e, env, real, functions=None, varying=frozenset(), principal=True):
    functions = {} if functions is None else functions

    def ev(a):
        return value(a, env, real, functions, varying, principal)

    def constant(a):
        # Expr.varList includes arguments of function metavariables, as required.
        return principal and not (variables(a) & varying)

    if not isinstance(e, (list, tuple)) or not e:
        raise Unsupported(f'not a numerical expression: {e!r}')
    kind, *args = e
    if kind == 'var':
        try:
            return env[args[0]]
        except KeyError:
            raise Unsupported(f'unassigned variable {args[0]}') from None
    if kind == 'int':
        return mp.mpf(args[0])
    if e in (('const', 'pi'), ('pi',)):
        return +mp.pi
    if kind == 'app1':
        return unary(args[0], ev(args[1]), real, constant(args[1]))
    if kind == 'app2':
        op, a, b = args
        u, v = ev(a), ev(b)
        if op == 'add':
            return u + v
        if op == 'sub':
            return u - v
        if op == 'mul':
            return u * v
        if op == 'div':
            require(not near(v))
            return u / v
        if op == 'root':
            require(near(v, 2) and (u >= 0 if real else constant(a) or slit(u) or near(u)))
            return mp.sqrt(u if real else axis(u))
    if kind == 'pow':
        a, b = args
        u, p = ev(a), ev(b)
        if integer(p):
            k = int(mp.nint(mp.re(p)))
            require(not near(u) or (k >= 0 and closed(b)))
            return u ** k
        require(u > tol() if real else (not near(u) if constant(a) else slit(u)))
        return mp.power(u if real else axis(u), p)
    if kind == 'fn':
        name, actual = args
        if name not in functions:
            raise Unsupported(f'no sample function for {name}')
        actual = tuple(ev(a) for a in actual)
        f = functions[name]
        if isinstance(f, Function):
            if len(actual) != 1:
                raise Unsupported(f'non-unary instantiation of {name}')
            return value(f.body, env | {f.x: actual[0]}, real, functions, varying | {f.x}, principal)
        return mp.mpf(f)
    if kind == 'head':
        try:
            answer = head(args[0], [ev(a) for a in args[1]], real)
        except (mp.libmp.NoConvergence, ValueError, ZeroDivisionError, OverflowError) as exc:
            raise Unsupported(f'{args[0]}: {type(exc).__name__} computing value') from exc
        if not mp.isfinite(answer) or (real and not near(mp.im(answer))):
            raise Unsupported(f'nonfinite or nonreal result from {args[0]}')
        return mp.re(answer) if real else answer
    if kind == 'bind' and args[0] == 'calculus1#diff':
        _, x, (body,), (at,) = args
        p = ev(at)
        step = mp.mpf(10) ** -(mp.mp.dps // 3)
        f = lambda t: value(body, env | {x: t}, real, functions, varying | {x}, False)
        center = f(p)
        shifts = [step, -step] if real else [step, -step, step * mp.j, -step * mp.j]
        slopes = [(f(p + h) - center) / h for h in shifts]
        if any(abs(j - slopes[0]) > mp.sqrt(step) * (1 + abs(slopes[0])) for j in slopes[1:]):
            raise Unsupported('cannot evaluate calculus1#diff near a possible cusp or cut')
        return mp.fsum(slopes) / len(slopes)
    if kind == 'bind' and args[0] == 'arith1#sum':
        _, x, bodies, params = args
        lo, hi = map(ev, params)
        require(integer(lo) and near(mp.im(hi)))
        start, stop = int(mp.nint(mp.re(lo))), int(mp.floor(mp.re(hi)))
        if stop - start > 100:
            raise Unsupported('more than 101 summands')
        body, = bodies
        return mp.fsum(value(body, env | {x: mp.mpf(j)}, real, functions, varying | {x}, False) for j in range(start, stop + 1))
    raise Unsupported(f'expression constructor {kind}')


@lru_cache(maxsize=4096)
def is_closed(e):
    if not isinstance(e, tuple) or not e:
        return True
    if e[0] in ('var', 'fn', 'head', 'bind'):
        return False
    return all(is_closed(a) for a in e)


def closed(e):
    return is_closed(freeze(e))
