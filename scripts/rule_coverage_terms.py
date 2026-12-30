"""Translate compiled patterns and guards; unsupported data must stay unknown."""
from dataclasses import dataclass
from itertools import product

import mpmath as mp

from range_conditions import holds, structurally_rational, substitute
from range_sampling import notation, point_passes, walk
from range_statements import Unsupported
from range_values import IRRATIONAL, Function, NoValue, closed, integer, value, variables


BIN = {'plus': 'add', 'minus': 'sub', 'times': 'mul', 'divide': 'div', 'root': 'root'}
REL = {'neq': 'ne', 'eq': 'eq', 'gt': 'gt', 'geq': 'ge'}
POINT = {'away_from_zeros': 'nonzero', 'off_cut_real': 'positive', 'off_cut_real_thin': 'positive',
         'off_cut_complex': 'off cut'}


def signature(node):
    return node['cd'], node['name']


def binder(node):
    if node['kind'] == 'OMBIND' and signature(node['binder']) == ('fns1', 'lambda'):
        x, = node['variables']
        return x['name'], node['object']
    raise Unsupported('expected unary exported lambda')


def term(node, integral=None):
    k = node['kind']
    if k == 'OMV':
        return ('var', node['name'])
    if k == 'OMI':
        return ('int', int(node['integer']))
    if k == 'OMS':
        return ('const', 'pi') if signature(node) == ('nums1', 'pi') else ('head', '#'.join(signature(node)), ())
    if k != 'OMA':
        raise Unsupported(f'OpenMath node {k}')
    op, args = node['applicant'], node['arguments']
    ev = lambda a: term(a, integral)
    if op['kind'] == 'OMV':
        return ('fn', op['name'], tuple(map(ev, args)))
    if op['kind'] == 'OMA' and op['applicant']['kind'] == 'OMS':
        head = signature(op['applicant'])
        if head == ('calculus1', 'int') and integral is not None:
            at, = args
            return integral(*binder(op['arguments'][0]), ev(at))
        if head == ('calculus1', 'diff'):
            at, = args
            fn, = op['arguments']
            x, body = binder(fn)
            return ('bind', 'calculus1#diff', x, (ev(body),), (ev(at),))
    if op['kind'] != 'OMS':
        raise Unsupported(f'OpenMath applicand {op["kind"]}')
    cd, name = signature(op)
    if (cd, name) == ('calculus1', 'int') and integral is not None:
        return integral(*binder(args[0]), None)
    if (cd, name) == ('arith1', 'sum'):
        interval, fn = args
        if signature(interval['applicant']) != ('interval1', 'integer_interval'):
            raise Unsupported('sum over a noninteger interval')
        x, body = binder(fn)
        return ('bind', 'arith1#sum', x, (ev(body),), tuple(map(ev, interval['arguments'])))
    if (cd, name) == ('calculus1', 'diff'):
        fn, at = args
        x, body = binder(fn)
        return ('bind', 'calculus1#diff', x, (ev(body),), (ev(at),))
    if any(a['kind'] == 'OMBIND' for a in args):
        bodies, params = [], []
        x = None
        for a in args:
            if a['kind'] == 'OMBIND':
                y, b = binder(a)
                if x is not None and x != y:
                    raise Unsupported(f'incompatible binders in {cd}#{name}')
                x = y
                bodies.append(ev(b))
            else:
                params.append(ev(a))
        return ('bind', f'{cd}#{name}', x, tuple(bodies), tuple(params))
    args = tuple(map(ev, args))
    if cd == 'arith1' and name == 'power':
        return ('pow', *args)
    if cd == 'arith1' and name in BIN:
        return ('app2', BIN[name], *args)
    if cd == 'arith1' and name in ('abs', 'unary_minus'):
        return ('app1', 'abs' if name == 'abs' else 'neg', *args)
    if cd == 'transc1':
        return ('app1', name, *args)
    return ('head', f'{cd}#{name}', args)


def condition(node):
    cd, name = signature(node['applicant'])
    a = node['arguments']
    if cd == 'logic1' and name in ('or', 'and'):
        return (name, *map(condition, a))
    if cd == 'relation1' and name in REL:
        return (REL[name], *map(term, a))
    if cd == 'set1' and name in ('in', 'notin') and signature(a[1]) in (('setname1', 'Z'), ('setname1', 'Q')):
        return (('n' if name == 'notin' else '') + ('int' if a[1]['name'] == 'Z' else 'rat'), term(a[0]))
    if (cd, name) == ('osr1', 'defined'):
        return ('defined', term(a[0]))
    bs, params = [], []
    x = None
    for arg in a:
        if arg['kind'] == 'OMBIND':
            y, b = binder(arg)
            if x is not None and x != y:
                raise Unsupported(f'incompatible binders in {cd}#{name}')
            x = y
            bs.append(term(b))
        else:
            params.append(term(arg))
    if x is None:
        raise Unsupported(f'condition {cd}#{name}')
    if cd == 'osr1' and name in POINT:
        return ('point', name, x, bs[0])
    return ('pred', f'{cd}#{name}', x, tuple(bs), tuple(params))


def writeup(node, x, body):
    """Recover named residuals from their exported lambdas (names are local to this statement)."""
    integrals, substs = [], []

    def residual(y, integrand, at):
        if y != x:
            raise Unsupported('residual binder not the source binder')
        h = f'I{len(integrals) + 1}'
        integrals.append((h, term(integrand)))
        if at is not None and at != ('var', x):
            substs.append((h, at))
        return ('var', h)

    nodex, result = binder(node['replacement'])
    if nodex != x:
        raise Unsupported('replacement binder not the source binder')
    result = term(result, residual)
    cn = [condition(c) for c in node['conditions']]
    plain = [c for c in cn if not any(y[0] == 'point' for y in walk(c))]
    return dict(x=x, body=body, result=result, integrals=integrals, substs=substs, conditions=plain,
                excluded=[], offCutReal=[], offCutComplex=[])


def pattern(r):
    x, body = binder(r['pattern']['arguments'][0])
    return x, term(body)


def rename(origin, variant):
    """Role correspondence only. Do not infer inequivalence from a failed alignment."""
    x, old = origin
    y, new = variant
    mapping, functions, reverse = {y: x}, {}, {x: y}

    def both(a, b):
        if a[0] == 'var' and b[0] == 'fn' and tuple(b[2]) == (('var', y),) and a[1] != x:
            functions[b[1]] = (a[1], True)
        elif a[0] == 'fn' and b[0] == 'var' and tuple(a[2]) == (('var', x),) and b[1] != y:
            mapping[b[1]] = (a[1], True)
        elif a[0] != b[0]:
            raise Unsupported('variant pattern does not align with the sampled source')
        elif a[0] == 'var':
            if mapping.get(b[1], a[1]) != a[1] or reverse.get(a[1], b[1]) != b[1]:
                raise Unsupported('variant parameter correspondence is not bijective')
            mapping[b[1]], reverse[a[1]] = a[1], b[1]
        elif a[0] == 'fn' and len(a[2]) == len(b[2]):
            if functions.setdefault(b[1], (a[1], False)) != (a[1], False):
                raise Unsupported('ambiguous function roles')
            for ai, bi in zip(a[2], b[2]):
                both(ai, bi)
        elif a[0] == 'pow':
            both(a[1], b[1]); both(a[2], b[2])
        elif a[0] in ('app1', 'app2') and a[1] == b[1]:
            for ai, bi in zip(a[2:], b[2:]):
                both(ai, bi)
        elif a[0] == 'head' and a[1] == b[1] and len(a[2]) == len(b[2]):
            for ai, bi in zip(a[2], b[2]):
                both(ai, bi)
        elif a != b:
            raise Unsupported('variant pattern does not align with the sampled source')
    both(old, new)
    return mapping, functions


def remap(env, fs, names, functions, real):
    out = dict(env)
    out[None] = set(env[None])
    sf = dict(fs)
    irr = set(env.get(IRRATIONAL, ()))
    for dest, src in names.items():
        if isinstance(src, tuple):
            name, _ = src
            if name not in fs:
                raise Unsupported(f'no sample function for {name}')
            f = fs[name]
            if isinstance(f, Function):
                if f.x in variables(f.body):
                    raise Unsupported(f'cannot align function {name} with a scalar')
                f = value(f.body, env, real, fs)
            out[dest] = mp.mpf(f)
            irr.discard(dest)
        elif src in env:
            out[dest] = env[src]
            out[None].discard(dest)
            irr.discard(dest)
            if src in env.get(IRRATIONAL, ()):
                irr.add(dest)
            if src in env[None]:
                out[None].add(dest)
    for dest, (src, from_scalar) in functions.items():
        if from_scalar and src in env:
            # A complex constant is still a function; use a fresh parameter as its value.
            key = f'<constant-{dest}>'
            out[key] = env[src]
            if src in env[None]:
                out[None].add(key)
            sf[dest] = Function('<arg>', ('var', key))
        elif isinstance(src, Function) or src in fs:
            f = src if isinstance(src, Function) else fs[src]
            if isinstance(f, Function):
                free = variables(f.body) - {f.x}
                body = f.body
                for v in sorted(free):
                    if v not in env:
                        raise Unsupported(f'function {src} has an unbound parameter {v}')
                    key = f'<constant-{dest}:{v}>'
                    out[key] = env[v]
                    if v in env[None]:
                        out[None].add(key)
                    body = substitute(body, v, ('var', key))
                f = Function(f.x, body)
            sf[dest] = f
    out[None] = frozenset(out[None])
    if irr:
        out[IRRATIONAL] = frozenset(irr)
    else:
        out.pop(IRRATIONAL, None)
    return out, sf


def guard(c, env, fs, real, t):
    k, *a = c
    if k == 'point':
        name, x, e = a
        if name == 'off_cut_complex' and real or name in ('off_cut_real', 'off_cut_real_thin') and not real:
            return True
        return point_passes(POINT[name], e, env | {x: t}, fs, real, {x})
    if k in ('or', 'and'):
        return junction((lambda d=d: guard(d, env, fs, real, t) for d in a), k == 'or')
    return holds(c, env, real, fs)


def junction(tests, want=False):
    """Strong Kleene AND (OR with want=True); a decisive branch beats unknown."""
    reason = None
    for check in tests:
        try:
            if check() == want:
                return want
        except Unsupported as exc:
            reason = exc
    if reason:
        raise reason
    return not want


@dataclass
class Compiled:
    record: dict
    align_roles: bool = False
    max_matches: int = 512

    def __post_init__(self):
        self.pat = pattern(self.record)
        self.guards = []
        for c in self.record['conditions']:
            try:
                self.guards.append(condition(c))
            except (Unsupported, KeyError, ValueError, IndexError) as exc:
                self.guards.append(('unsupported', str(exc)))

    def covers(self, origin, env, fs, real, t, *, exclusions=None):
        failed, unknown = False, None
        try:
            names, functions = rename(origin, self.pat)
            old_env, old_fs = remap(env, fs, names, functions, real)
            if self.covers_at(old_env, old_fs, real, t, exclusions=exclusions):
                return True
            failed = True
        except Unsupported as exc:
            unknown = exc
        if not self.align_roles:
            if unknown:
                raise unknown
            return False
        from rule_coverage_alignment import maps, rational_roles, specialize
        independent = {v['variable'] for v in self.record.get('independent', ())}
        def aligned_match(src, positive_only=False, *, fs=fs):
            nonlocal failed, unknown
            for captures, functions in maps(src, self.pat, env, fs, real, independent, max_matches=self.max_matches):
                try:
                    aligned, aligned_fs = remap(env, fs, {}, functions, real)
                    literals = aligned[None]
                    aligned = {k: v for k, v in aligned.items() if k and k.startswith('<constant-')}
                    aligned[None] = (literals & aligned.keys()) | frozenset(
                        name for name, expr in captures.items() if structurally_rational(expr, env))
                    aligned[IRRATIONAL] = frozenset(name for name, expr in captures.items()
                                                   if expr[0] == 'var' and expr[1] in env.get(IRRATIONAL, ()))
                    for name, expr in captures.items():
                        aligned[name] = value(expr, env, real, fs)
                    if self.covers_at(aligned, aligned_fs, real, t, exclusions=None if positive_only else exclusions):
                        return True
                    if not positive_only:
                        failed = True
                except (NoValue, Unsupported) as exc:
                    unknown = exc
            return False

        if aligned_match(origin):
            return True
        x, body = origin
        try:
            chart = specialize(body, x, env, fs)
        except (NoValue, Unsupported):
            chart = body
        if chart != body and aligned_match((x, chart), positive_only=True):
            return True
        if any(e[0] == 'pow' and e[1][0] == 'fn' and e[2] == ('int', -1) for e in walk(self.pat[1])):
            split, new_fs = rational_roles(body, x, fs)
            if split != body and aligned_match((x, split), positive_only=True, fs=new_fs):
                return True
        if failed and (unknown is None or str(unknown) == 'variant pattern does not align with the sampled source'):
            return False
        raise Unsupported(str(unknown or 'no consistent parameter map for the exported pattern'))

    def covers_at(self, env, fs, real, t, *, exclusions=None):
        if not self.align_roles:
            return self._covers_fixed(env, fs, real, t, exclusions=exclusions)
        source_functions = {e[1] for e in walk(self.pat[1]) if e[0] == 'fn'}
        unused = {e[1] for e in walk(self.guards) if e[0] == 'fn'} - source_functions
        if not unused:
            return self._covers_fixed(env, fs, real, t, exclusions=exclusions)
        fixed = {k: v for k, v in fs.items() if k not in unused}
        try:
            # A witness-independent failed guard excludes the instance outright.
            return self._covers_fixed(env, fixed, real, t, exclusions=exclusions)
        except Unsupported:
            pass
        missing = sorted(unused)
        if len(missing) <= 2:
            choices = [(fs[k], 1, -1, 2, 0) if k in fs else (1, -1, 2, 0) for k in missing]
            for constants in product(*choices):
                trial = fixed | dict(zip(missing, constants))
                try:
                    if self._covers_fixed(env, trial, real, t):
                        return True
                except (NoValue, Unsupported):
                    continue
        # These metavariables aren't fixed by a match of the source pattern.
        # An unsuccessful finite search cannot rule out another instantiation.
        raise Unsupported('no certified assignment found for exported auxiliary functions: ' + ', '.join(missing))

    def _covers_fixed(self, env, fs, real, t, *, exclusions=None):
        x, body = self.pat
        point_env = env | {x: t}
        domain = 'real' if real else 'complex'

        def check(c):
            if c[0] == 'unsupported':
                raise Unsupported(c[1])
            passed = guard(c, env, fs, real, t)
            if not passed and exclusions is not None:
                exclusions.append({"false guard": c})
            return passed

        def source():
            try:
                value(body, point_env, real, fs, {x})
                return True
            except NoValue as exc:
                if exclusions is not None:
                    exclusions.append({"source undefined": str(exc) or repr(body)})
                return False

        if not junction([*(lambda c=c: check(c) for c in self.guards), source]):
            return False
        if domain in self.record['full']:
            return True
        # v1 only: do not silently read its powers as fractional. Unknown binder
        # or residual-variable-dependent exponents are not evidence of exclusion.
        d = writeup(self.record, x, body)
        if d['substs']:
            raise Unsupported('integer proof with a changed residual coordinate')
        for e in walk([body, d['result'], [e for _, e in d['integrals']]]):
            if e[0] == 'pow':
                if x in variables(e[2]):
                    raise Unsupported('integer proof has a varying exponent')
                if not integer(value(e[2], point_env, real, fs, {x})):
                    if exclusions is not None:
                        exclusions.append({"noninteger order": e[2]})
                    return False
        return True
