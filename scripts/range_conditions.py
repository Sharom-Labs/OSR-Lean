"""Global parameter predicates and metadata-to-statement condition matching.

A numerical check at x is not a proof of a predicate quantified over x. Decide such
predicates only on supported concrete function families, or from an explicit violation.
"""
from fractions import Fraction
from itertools import product, zip_longest

import mpmath as mp

from range_labels import read_infix
from range_statements import Unsupported
from range_values import IRRATIONAL, Function, NoValue, fraction, freeze, integer, near, slit, tol, value, variables


def inst(e, fs, stack=frozenset(), total_vars=frozenset()):
    """Inline concrete functions without forgetting the arguments' definedness."""
    if not isinstance(e, (tuple, list)) or not e:
        return e
    if e[0] == 'fn' and len(e) == 3 and e[1] in fs:
        name, args = e[1:]
        if name in stack:
            raise Unsupported(f'recursive function sample {name}')
        f = fs[name]
        args = tuple(inst(a, fs, stack, total_vars) for a in args)
        if isinstance(f, Function):
            if len(args) != 1:
                raise Unsupported(f'non-unary function sample {name}')
            body = inst(f.body, fs, stack | {name}, total_vars)
            if args[0] != ('var', f.x):
                body = substitute(body, f.x, args[0])
        else:
            try:
                q = Fraction(f)
            except (ValueError, TypeError, ZeroDivisionError) as exc:
                raise Unsupported(f'unsupported value for sample function {name}') from exc
            body = ('int', q.numerator)
            if q.denominator != 1:
                body = ('app2', 'div', body, ('int', q.denominator))
        # Lean requires *all* arguments to be defined, even if f ignores them.
        for a in args:
            if a[0] == 'int' or (a[0] == 'var' and a[1] in total_vars):
                continue
            body = ('app2', 'add', body, ('app2', 'mul', ('int', 0), a))
        return body
    return tuple(inst(a, fs, stack, total_vars) for a in e)


def substitute(e, x, replacement):
    if isinstance(e, (list, tuple)) and e:
        if e == ('var', x):
            return replacement
        if e[0] == 'bind':
            raise Unsupported('substitution through a binder')
        return tuple(substitute(a, x, replacement) for a in e)
    return e


def polynomial_division(p, q):
    """Return coefficient lists (quotient, remainder) without sampling at points."""
    if not q or near(q[-1]):
        return None
    p = list(p)
    quotient = [0] * max(0, len(p) - len(q) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = p.pop() / q[-1]
        for j, c in enumerate(q[:-1]):
            p[i + j] -= quotient[i] * c
    return quotient or [0], p or [0]


def polynomial(e, x, env, real):
    """Coefficient list for a small, everywhere-defined polynomial in x, or None."""
    if x not in variables(e):
        try:
            return [value(e, env, real)]
        except (NoValue, Unsupported):
            return None
    if e == ('var', x):
        return [0, 1]

    def combine(p, q, op):
        if p is None or q is None:
            return None
        if op == 'mul':
            out = [0] * (len(p) + len(q) - 1)
            if len(out) > 17:
                return None
            for i, j in product(range(len(p)), range(len(q))):
                out[i + j] += p[i] * q[j]
        else:
            out = [0] * max(len(p), len(q))
            for i, a in enumerate(p):
                out[i] = a
            for i, b in enumerate(q):
                out[i] += b if op == 'add' else -b
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out

    if e[0] == 'bind':
        _, op, binder, bodies, args = e
        if args == (('var', x),) and op in ('rubi1#PolynomialRemainder',
                                            'rubi1#PolynomialQuotient', 'calculus1#diff'):
            ps = [polynomial(b, binder, env, real) for b in bodies]
            if any(p is None for p in ps):
                return None
            if op == 'calculus1#diff':
                return [i * a for i, a in enumerate(ps[0]) if i] or [0]
            qr = polynomial_division(*ps)
            if qr is not None:
                coeffs = qr[op.endswith('Remainder')]
                while len(coeffs) > 1 and coeffs[-1] == 0:
                    coeffs.pop()
                return coeffs
        return None

    if e[:1] == ('app2',) and e[1] in ('add', 'sub', 'mul'):
        return combine(polynomial(e[2], x, env, real), polynomial(e[3], x, env, real), e[1])
    if e[:2] == ('app2', 'div') and x not in variables(e[3]):
        p, q = (polynomial(t, x, env, real) for t in e[2:])
        return [a / q[0] for a in p] if p is not None and q is not None and q[0] != 0 else None
    if e[:2] == ('app1', 'neg'):
        p = polynomial(e[2], x, env, real)
        return None if p is None else [-a for a in p]
    if e[0] == 'pow' and x not in variables(e[2]):
        q = polynomial(e[2], x, env, real)
        if q is None or not integer(q[0]) or not 0 < mp.re(q[0]) <= 16:
            return None
        p = polynomial(e[1], x, env, real)
        out = [1] if p is not None else None
        for _ in range(int(mp.nint(mp.re(q[0])))):
            out = combine(out, p, 'mul')
        return out
    return None


def open_domain(e, x, env, real):
    """True if structural continuity/open-primitive criteria apply; None otherwise."""
    if x not in variables(e) or polynomial(e, x, env, real) is not None:
        return True
    if e[0] in ('app1', 'app2', 'pow'):
        if e[:2] in (('app2', 'root'), ('app1', 'arcsin'), ('app1', 'arccos'), ('app1', 'arccosh')):
            # A sqrt or real inverse-trig boundary may belong to a nonopen domain.
            return None
        if e[:2] == ('app1', 'abs') or e[:2] == ('app1', 'ln') and not real:
            # Domains open, but the values need not be continuous on an open domain.
            return None
        if e[0] == 'pow' and x in variables(e[2]):
            return None
        a = e[1:] if e[0] == 'pow' else e[2:]
        return True if all(open_domain(v, x, env, real) for v in a) else None
    return None


def affine_root(e, x, env, real):
    """An affine radicand in the square-root primitive, with nonzero slope."""
    # The inliner retains `0*x` for the domain of an ignored argument. For
    # an everywhere-defined argument it does not change the domain.
    if e[:2] == ('app2', 'add') and e[3][:3] == ('app2', 'mul', ('int', 0)):
        if polynomial(e[3][3], x, env, real) is not None:
            e = e[2]
    if e[:2] == ('app2', 'root') and e[3] == ('int', 2):
        p = polynomial(e[2], x, env, real)
        if p is not None and len(p) == 2:
            return p
    return None


def entire(e, x, env, real):
    """A structural certificate for an everywhere-analytic elementary sample."""
    if x not in variables(e):
        try:
            value(e, env, real)
            return True
        except (NoValue, Unsupported):
            return False
    if e == ('var', x):
        return True
    if e[0] == 'app1' and e[1] in ('sin', 'cos', 'exp', 'sinh', 'cosh', 'neg'):
        return entire(e[2], x, env, real)
    if e[0] == 'app2' and e[1] in ('add', 'sub', 'mul'):
        return all(entire(a, x, env, real) for a in e[2:])
    if e[0] == 'pow' and e[2][0] == 'int' and e[2][1] >= 0:
        return entire(e[1], x, env, real)
    return False


def simple_crossing(e, x, env, real):
    """A nonconstant affine function or its reciprocal crosses a real endpoint."""
    if e[:3] == ('app2', 'add', ('int', 0)):
        return simple_crossing(e[3], x, env, real)
    if e[:2] in (('app2', 'add'), ('app2', 'sub')) and e[3][:3] == ('app2', 'mul', ('int', 0)):
        return simple_crossing(e[2], x, env, real)
    if e[0] == 'pow' and e[2] == ('int', -1):
        return simple_crossing(e[1], x, env, real)
    p = polynomial(e, x, env, real)
    return p is not None and len(p) == 2 and not near(p[1])


def has_open_smooth_chart(e, x, env, real):
    """All neighborhoods on which e is defined are smooth, structurally.

    A real branch endpoint may have a neighborhood in the source domain
    (sqrt(x²) is the standard counterexample). Only admit an affine inner
    term at such endpoints, where crossing the boundary excludes a neighborhood.
    """
    if x not in variables(e) or polynomial(e, x, env, real) is not None:
        return True
    if e[0] == 'app1':
        _, op, a = e
        if op == 'abs' or (op == 'ln' and not real) or (op == 'tan' and real):
            return False
        if real and op in ('arcsin', 'arccos', 'arccosh'):
            return simple_crossing(a, x, env, real)
        if op in {'ln', 'neg', 'exp', 'sin', 'cos', 'tan', 'cot', 'sec', 'csc',
                  'sinh', 'cosh', 'tanh', 'coth', 'sech', 'csch', 'arctan',
                  'arcsin', 'arccos', 'arcsinh', 'arccosh', 'arctanh'}:
            return has_open_smooth_chart(a, x, env, real)
    if e[0] == 'pow' and x not in variables(e[2]):
        return has_open_smooth_chart(e[1], x, env, real)
    if e[0] == 'app2':
        op, a, b = e[1:]
        if op in ('add', 'sub') and b[:3] == ('app2', 'mul', ('int', 0)):
            # This term restricts where the first summand is defined and never
            # changes its value there. Do not assume b's own differentiability.
            return has_open_smooth_chart(a, x, env, real)
        if op in ('add', 'sub', 'mul', 'div'):
            return all(has_open_smooth_chart(t, x, env, real) for t in (a, b))
        if op == 'root' and b == ('int', 2):
            return simple_crossing(a, x, env, real)
    return False


def rational_function(e, x, env, real):
    """Certify quotients built from polynomials; never infer this from local values."""
    if polynomial(e, x, env, real) is not None:
        return True
    if e[:2] == ('app1', 'neg'):
        return rational_function(e[2], x, env, real)
    if e[:1] == ('app2',) and e[1] in ('add', 'sub', 'mul'):
        return all(rational_function(a, x, env, real) for a in e[2:])
    if e[:2] == ('app2', 'div'):
        den = polynomial(e[3], x, env, real)
        return den is not None and any(den) and rational_function(e[2], x, env, real)
    if e[0] == 'pow' and x not in variables(e[2]):
        n = polynomial(e[2], x, env, real)
        if n is not None and integer(n[0]):
            if mp.re(n[0]) > 0:
                return rational_function(e[1], x, env, real)
            base = polynomial(e[1], x, env, real)
            return base is not None and any(base)
    return False


def multiply_polynomials(a, b):
    if len(a) + len(b) > 18:
        raise Unsupported('rational-function degree exceeds the audit bound')
    c = [0] * (len(a) + len(b) - 1)
    for i, j in product(range(len(a)), range(len(b))):
        c[i+j] += a[i] * b[j]
    return c


def rational_quotient(e, x, env, real):
    """Formal numerator and denominator on the domain of the written expression."""
    p = polynomial(e, x, env, real)
    if p is not None:
        return p, [1]
    if e[0] == 'app2' and e[1] in ('mul', 'div', 'add', 'sub'):
        op, l, r = e[1:]
        a, b = rational_quotient(l, x, env, real)
        c, d = rational_quotient(r, x, env, real)
        if op == 'div':
            if not any(c):
                raise NoValue('division by an identically zero rational function')
            c, d = d, c
        den = multiply_polynomials(b, d)
        if op in ('mul', 'div'):
            return multiply_polynomials(a, c), den
        sign = 1 if op == 'add' else -1
        return [u + sign*v for u, v in zip_longest(multiply_polynomials(a, d),
                multiply_polynomials(b, c), fillvalue=0)], den
    if e[:2] == ('app1', 'neg'):
        a, b = rational_quotient(e[2], x, env, real)
        return [-c for c in a], b
    if e[0] == 'pow' and x not in variables(e[2]):
        n = value(e[2], env, real)
        if integer(n) and 0 < abs(n) <= 16:
            a, b = rational_quotient(e[1], x, env, real)
            n = int(mp.nint(mp.re(n)))
            if n < 0:
                if not any(a):
                    raise NoValue('negative power of an identically zero rational function')
                a, b, n = b, a, -n
            p, q = [1], [1]
            for _ in range(n):
                p, q = multiply_polynomials(p, a), multiply_polynomials(q, b)
            return p, q
    raise Unsupported('not a rational function of the integration variable')


def quotient_constant(p, q):
    """Recover the constant value of a formal rational expression, if any."""
    i = next(i for i, z in enumerate(q) if z != 0)
    k = (p[i] if i < len(p) else 0) / q[i]
    return k if all(near(u, k * v) for u, v in zip_longest(p, q, fillvalue=0)) else None


def simple_transcendental(e, x):
    """The concrete sin/exp charts (possibly with the inliner's domain guard)."""
    if e[:2] == ('app2', 'add') and e[3] == ('app2', 'mul', ('int', 0), ('var', x)):
        e = e[2]
    return e in (('app1', 'sin', ('var', x)), ('app1', 'exp', ('var', x)))


def countable_fibres(e, x, env, real):
    """Certify concrete compositions that cannot be constant on any open set.

    Every fibre of each admitted nonconstant primitive is at most countable;
    countable fibres compose, independently of any cuts or missing domain.
    """
    if p := polynomial(e, x, env, real):
        return len(p) > 1
    if e[0] == 'app1' and e[1] in {
            'neg', 'exp', 'ln', 'sin', 'cos', 'tan', 'cot', 'sec', 'csc',
            'sinh', 'cosh', 'tanh', 'coth', 'sech', 'csch',
            'arcsin', 'arccos', 'arctan', 'arcsinh', 'arccosh', 'arctanh'}:
        return countable_fibres(e[2], x, env, real)
    if e[0] == 'pow':
        p = polynomial(e[2], x, env, real)
        return p is not None and len(p) == 1 and not near(p[0]) and countable_fibres(e[1], x, env, real)
    if e[0] == 'app2':
        op, a, b = e[1:]
        if op in ('add', 'sub') and b[:3] == ('app2', 'mul', ('int', 0)):
            # Only restrict the domain, including the inliner's 0*argument.
            return countable_fibres(a, x, env, real)
        if op in ('add', 'sub', 'mul', 'div'):
            for c, w in ((a, b), (b, a)):
                p = polynomial(c, x, env, real)
                if p is not None and len(p) == 1 and (op in ('add', 'sub') or not near(p[0])):
                    return countable_fibres(w, x, env, real)
        if op == 'root':
            p = polynomial(b, x, env, real)
            return p is not None and len(p) == 1 and integer(p[0]) and mp.re(p[0]) > 0 and countable_fibres(a, x, env, real)
    return False


def has_polynomial_pole(e, x, env, real):
    """Find a denominator forced to vanish, without relying on a near-zero probe."""
    if e[:2] == ('app2', 'div'):
        den = e[3]
    elif e[0] == 'pow' and e[2][0] == 'int' and e[2][1] < 0:
        den = e[1]
    else:
        den = None
    if den is not None:
        p = polynomial(den, x, env, real)
        if p is not None:
            while len(p) > 1 and p[-1] == 0:
                p.pop()
            # A nonconstant complex polynomial, or an odd-degree real one,
            # has a root. The strict inverse is undefined at that root even
            # when the surrounding rational expression cancels the factor.
            if p == [0] or (len(p) > 1 and not near(p[-1]) and (not real or len(p) % 2 == 0)):
                return True
    children = {'app1': e[2:], 'app2': e[2:], 'pow': e[1:]}.get(e[0], ())
    return any(has_polynomial_pole(t, x, env, real) for t in children)


def global_probes(real):
    values = [mp.mpf(n) / d for n, d in ((0, 1), (1, 2), (-1, 2), (2, 1))]
    if not real:
        values.extend([mp.j / 2, 1 + mp.j / 2])
    return values


def predicate(name, x, bodies, args, env, real, fs, *, check_totality=True):
    if name == 'osr1#off_cut_complex' and real:
        return True
    bodies = [inst(e, fs, total_vars={x}) for e in bodies]
    params = [value(a, env, real, fs) for a in args]
    polys = [polynomial(e, x, env, real) for e in bodies]

    if name in ('audit#RationalIdentity', 'audit#RationalConstant'):
        # Rubi tests formal expressions. An exported OSR identity or constant
        # predicate still requires total functions and never takes this branch.
        try:
            (a, b), *other = [rational_quotient(e, x, env, real) for e in bodies]
        except NoValue:
            return False
        except Unsupported:
            if name == 'audit#RationalConstant':
                return predicate('osr1#constant', x, bodies, (), env, real, {})
            try:
                return predicate('osr1#identity', x, bodies, (), env, real, {}, check_totality=False)
            except Unsupported:
                raise Unsupported('written EqQ not resolved by rational identities or total formulas') from None
        if other:
            (c, d), = other
            return all(near(u, v) for u, v in zip_longest(multiply_polynomials(a, d),
                       multiply_polynomials(b, c), fillvalue=0))
        return quotient_constant(a, b) is not None

    if name in ('osr1#defined_near', 'osr1#open_domain'):
        if entire(bodies[0], x, env, real) or open_domain(bodies[0], x, env, real):
            return True
        if rad := affine_root(bodies[0], x, env, real):
            if name == 'osr1#open_domain':
                # The zero is in the primitive domain, yet arbitrarily close
                # points have negative real radicand.
                return False
            if real and (p := polys[1]) is not None and len(p) == 3:
                q = [rad[0] + rad[1] * p[0], rad[1] * p[1], rad[1] * p[2]]
                if q[2] > 0 and q[1] ** 2 == 4 * q[0] * q[2]:
                    return False
    elif name == 'osr1#nonconstant':
        if polys[0] is not None:
            return len(polys[0]) > 1
        if countable_fibres(bodies[0], x, env, real):
            return True
        if entire(bodies[0], x, env, real):
            # A separated pair of values disproves global constancy. An
            # everywhere-analytic function on R or C then cannot be locally constant.
            vals = [value(bodies[0], env | {x: mp.mpf(t)}, real) for t in (0, 1, -1, 2)]
            if any(not near(v, vals[0]) for v in vals[1:]):
                return True
    elif name == 'rubi1#DifferentFunctions':
        if all(p is not None for p in polys):
            return any(not near(a, b) for a, b in zip_longest(*polys, fillvalue=0))
        a, b = bodies
        for t in ('-2', '-0.7', '0', '0.6', '2'):
            point = env | {x: mp.mpf(t)}
            try:
                if not near(value(a, point, real, varying={x}), value(b, point, real, varying={x})):
                    return True
            except NoValue:
                pass
    elif name in ('osr1#rewrites', 'osr1#identity', 'osr1#agree'):
        a, b = bodies
        if (name == 'osr1#rewrites' and polys[1] is not None and all(near(c) for c in polys[1]) and
                a[:3] == ('app2', 'mul', ('int', 0))):
            # Wherever the incomplete source has a neighborhood, its value
            # is zero. A total zero target suffices; the source need not be total.
            return True
        if a == b and (name != 'osr1#identity' or entire(a, x, env, real)):
            return True
        if all(p is not None for p in polys):
            return all(near(c, d) for c, d in zip_longest(*polys, fillvalue=0))
        if name == 'osr1#identity' and check_totality and any(has_polynomial_pole(e, x, env, real) for e in bodies):
            return False
        if name == 'osr1#agree':
            try:
                (p, q), (r, s) = [rational_quotient(e, x, env, real) for e in bodies]
                return all(near(u, v) for u, v in zip_longest(multiply_polynomials(p, s),
                           multiply_polynomials(r, q), fillvalue=0))
            except NoValue:
                # An identically zero divisor leaves no common domain.
                return True
            except Unsupported:
                pass
        # One unequal pair refutes identity and agreement, without needing
        # either formula to be polynomial. For rewrites the source must have
        # an open neighborhood, which a polynomial source supplies.
        if name != 'osr1#rewrites' or polys[0] is not None:
            for t in global_probes(real):
                local = env | {x: t}
                try:
                    if not near(value(a, local, real, varying={x}), value(b, local, real, varying={x})):
                        return False
                except NoValue:
                    if name == 'osr1#rewrites':
                        return False
                except Unsupported:
                    continue
    elif name == 'osr1#off_cut_complex':
        a, = bodies
        if x not in variables(a):
            try:
                return slit(value(a, env, real))
            except NoValue:
                return False
    elif name in ('osr1#apart', 'osr1#above') and all(p is not None for p in polys):
        p = polynomial(('app2', 'sub', *bodies), x, env, real)
        if len(p) == 1:
            return not near(p[0]) if name == 'osr1#apart' else near(mp.im(p[0])) and mp.re(p[0]) > 0
        if not real:
            # A nonconstant complex polynomial takes every complex value.
            return False
        if len(p) == 2:
            return False
        if len(p) == 3:
            a, b, c = p
            discriminant = b*b - 4*a*c
            if name == 'osr1#apart':
                return discriminant < 0 and not near(discriminant)
            return c > 0 and discriminant < 0 and not near(discriminant)
    elif name == 'osr1#differentiable' and has_open_smooth_chart(bodies[0], x, env, real):
        return True
    elif name == 'rubi1#RationalFunctionQ':
        if rational_function(bodies[0], x, env, real):
            return not params[0]
        if simple_transcendental(bodies[0], x):
            return bool(params[0])
    elif name == 'osr1#piecewiseLinear' and polys[0] is not None:
        return len(polys[0]) == 2
    elif name in ('osr1#constant', 'rubi1#PolyQ'):
        if name == 'rubi1#PolyQ' and len(params) == 2:
            stride, negated = params
            if integer(stride) and mp.re(stride) > 0 and polys[0] is not None:
                n = int(mp.re(stride))
                in_power = all(k % n == 0 or a == 0 for k, a in enumerate(polys[0]))
                return in_power != bool(negated)
        elif polys[0] is not None:
            return (len(polys[0]) == 1 if name == 'osr1#constant'
                    else not params or len(polys[0]) - 1 <= mp.re(params[0]))
        if name == 'osr1#constant':
            samples = []
            for t in global_probes(real):
                try:
                    samples.append(value(bodies[0], env | {x: t}, real, varying={x}))
                except (NoValue, Unsupported):
                    continue
                if not near(samples[-1], samples[0]):
                    return False
    raise Unsupported(f'global predicate {name} for this function sample')


def holds(c, env, real, fs):
    kind, *args = c
    if kind == 'or':
        unknown = None
        for branch in args:
            try:
                if holds(branch, env, real, fs):
                    return True
            except Unsupported as exc:
                unknown = exc
        if unknown is not None:
            raise unknown
        return False
    if kind == 'pred':
        return predicate(*args, env, real, fs)
    if kind == 'offCutComplex' and real:
        return True
    try:
        u, *rest = [value(a, env, real, fs) for a in args]
    except NoValue:
        return False
    if kind == 'offCutComplex':
        return slit(u)
    if kind == 'defined':
        return True
    if kind in ('int', 'nint'):
        return integer(u) == (kind == 'int')
    if kind in ('rat', 'nrat'):
        if not near(mp.im(u)):
            return kind == 'nrat'
        if args[0][0] == 'var' and args[0][1] in env.get(IRRATIONAL, ()):
            return kind == 'nrat'
        if fraction(u) is not None:
            if structurally_rational(args[0], env):
                return kind == 'rat'
        raise Unsupported('rationality of a real approximation is not evidence')
    v, = rest
    if kind == 'eq':
        return near(u, v)
    if kind == 'ne':
        return not near(u, v)
    if kind in ('gt', 'ge'):
        return (near(mp.im(u)) and near(mp.im(v)) and
                (mp.re(u - v) > tol() or kind == 'ge' and near(u, v)))
    raise Unsupported(f'condition constructor {kind}')


def structurally_rational(e, env):
    k, *a = e
    if k == 'int':
        return True
    if k == 'var':
        # The input pool consists of rational and Gaussian rational literals. We do
        # not assume this for numbers obtained by solving an equation.
        return a[0] in env.get(None, ())
    if k == 'app2' and a[0] in ('add', 'sub', 'mul', 'div'):
        return all(structurally_rational(t, env) for t in a[1:])
    if k == 'pow' and a[1][0] == 'int':
        return structurally_rational(a[0], env)
    return False


PRED = {'DefinedNearQ': 'defined_near', 'OpenDomainQ': 'open_domain', 'NonconstantQ': 'nonconstant',
        'RewritesQ': 'rewrites', 'ConstQ': 'constant'}


def read_condition(text, rule):
    """Read FullForm range labels with the same expression translator as the generator."""
    import state_rubi_rules as st

    ctx = st.Ctx(rule['x'])
    ctx.v2, ctx.shapes = True, True
    ctx.funcs = st.function_names([rule['body'], rule['result'], rule['integrals'], rule['conditions']])

    def cond(t):
        if not isinstance(t, list):
            raise Unsupported('condition label is not FullForm (see the written statement)')
        h, *args = t
        if h == 'Or' and len(args) >= 2:
            return ('or', cond(args[0]), cond(['Or', *args[1:]]) if len(args) > 2 else cond(args[1]))
        if h == 'Not' and isinstance(args[0], list) and args[0][0] in ('IntegerQ', 'RationalQ'):
            return ('nint' if args[0][0] == 'IntegerQ' else 'nrat', st.conv(args[0][1], ctx, False))
        if h in PRED:
            return ('pred', 'osr1#' + PRED[h], ctx.x, [st.conv(a, ctx, False) for a in args], [])
        if h == 'OffCutComplex':
            h = 'OffCut'
        if h == 'DefinedQ':
            h = 'Defined'
        if h == 'NonintegerQ':
            h = 'NotIntegerQ'
        return st.literal([h, *args], ctx)

    try:
        return cond(st.si.parse_full_form(text))
    except (Unsupported, st.Unsupported, IndexError, KeyError, TypeError, ValueError, AssertionError) as exc:
        try:
            a, = read_infix(text)
            return a
        except (Unsupported, ValueError):
            raise Unsupported(f'cannot read condition label {text!r}: {exc}') from exc


def key(e):
    """Ignore association/order of commutative operands, not definedness or branch choices."""
    if not isinstance(e, (list, tuple)) or not e:
        return e
    if e[0] == 'pred' and e[1] == 'osr1#off_cut_complex' and len(e[3]) == 1 and not e[4]:
        return ('offCutComplex', key(e[3][0]))
    prefix = tuple(e[:2]) if isinstance(e[0], str) and e[0] == 'app2' else (e[0],)
    if prefix in (('app2', 'add'), ('app2', 'mul'), ('or',), ('eq',), ('ne',)):
        children = []
        for a in e[len(prefix):]:
            k = key(a)
            children.extend(k[len(prefix):] if prefix not in (('eq',), ('ne',)) and k[:len(prefix)] == prefix else [k])
        return (*prefix, *sorted(children, key=repr))
    return freeze([key(a) for a in e])


def condition_indices(text, rule):
    wanted = {key(read_condition(t, rule)) for t in text.split('; ')}
    actual = [key(c) for c in rule['conditions']]
    if wanted - set(actual):
        raise Unsupported('range label does not identify literal parameter conditions in the Lean declaration')
    return frozenset(i for i, c in enumerate(actual) if c in wanted)
