"""Literal, ordered-downvalue evaluation for the two-angle .m fragment.

Only the Wolfram syntax used here is supported: the x_Symbol binder, repeated
named blanks, optional blanks, Flat/Orderless Plus and Times, and finite
integer Table. No pattern is inferred from an angle's algebraic coefficients.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

Number = (int, Fraction)
DEFAULT = {'Add': 0, 'Multiply': 1, 'Power': 1}


class WrittenConditionExcluded(ValueError):
    """A primitive's written condition rejected a probe."""

    def __init__(self, condition):
        super().__init__('point excluded by a written condition')
        self.condition = condition


def check_with_redispatch(result, check, alternative):
    """Retry once with a separately selected result; never drop a condition.

    The caller's family must justify the alternative from the failed condition
    and exact probe parameters. `check` verifies each attempted result at the
    original probe. Derivative failures are not eligible for redispatch.
    """
    try:
        return check(result), None
    except WrittenConditionExcluded as exc:
        specialized = alternative(exc.condition)
        if specialized is None:
            raise
        return check(specialized), specialized


def freeze(t):
    return tuple(map(freeze, t)) if isinstance(t, list) else t


def at(t, head):
    return isinstance(t, tuple) and t[0] == head


def free_of(t, s):
    return t != s and (not isinstance(t, tuple) or all(free_of(a, s) for a in t))


def mul(*args):
    constant, factors = 1, Counter()
    for t in args:
        for a in (t[1:] if at(t, 'Multiply') else (t,)):
            if isinstance(a, Number):
                constant *= a
            elif at(a, 'Power') and isinstance(a[2], int):
                factors[a[1]] += a[2]
            else:
                factors[a] += 1
    i_turns, i_factor = divmod(factors.pop('I', 0), 2)
    if i_turns % 2:
        constant = -constant
    if i_factor:
        factors['I'] = 1
    if constant == 0:
        return 0
    terms = ([] if constant == 1 else [constant]) + [power(a, n) for a, n in factors.items() if n]
    return pack('Multiply', terms)


def add(*args):
    terms = Counter()
    for t in args:
        for a in (t[1:] if at(t, 'Add') else (t,)):
            if isinstance(a, Number):
                terms[1] += a
            elif at(a, 'Multiply') and isinstance(a[1], Number):
                terms[pack('Multiply', a[2:])] += a[1]
            else:
                terms[a] += 1
    return pack('Add', [mul(c, a) for a, c in terms.items() if c])


def pack(head, items):
    items = tuple(items)
    if not items:
        return DEFAULT[head]
    if len(items) == 1:
        return items[0]
    # Numbers first, then deterministic ordering for the orderless attributes.
    return (head, *sorted(items, key=lambda a: (not isinstance(a, Number), repr(a))))


def power(a, b):
    if b == 0:
        if a == 0:
            raise ValueError('Wolfram Power[0,0] is Indeterminate')
        return 1
    if b == 1:
        return a
    if a == 'I' and isinstance(b, int):
        return (1, 'I', -1, ('Multiply', -1, 'I'))[b % 4]
    if isinstance(a, Number) and isinstance(b, int):
        return Fraction(a) ** b
    if isinstance(b, int) and at(a, 'Power') and isinstance(a[2], int):
        return power(a[1], a[2]*b)
    if isinstance(b, int) and at(a, 'Multiply'):
        return mul(*(power(t, b) for t in a[1:]))
    return ('Power', a, b)


def integer(t):
    return isinstance(t, Number) and t == int(t)


def trig_constant(head, x):
    if head in ('Sin', 'Cos', 'Sinh', 'Cosh') and x == 0:
        return int(head in ('Cos', 'Cosh'))
    if head in ('Sin', 'Cos'):
        coeff = 1 if x == 'Pi' else x[1] if (at(x, 'Multiply') and len(x) == 3 and x[2] == 'Pi') else None
        if coeff is not None and integer(2*coeff):
            return (0, 1, 0, -1)[(int(2*coeff)+(head == 'Cos')) % 4]
    return (head, x)


def deferred_condition(t, env):
    if isinstance(t, tuple) and t[0] in ('And', 'Or', 'Not'):
        return (t[0], *(deferred_condition(a, env) for a in t[1:]))
    return eval_term(t, env)


def eval_term(tree, env):
    if not isinstance(tree, tuple):
        return env.get(tree, tree)
    h, *a = tree
    if h == 'ConditionalExpression':
        return h, eval_term(a[0], env), deferred_condition(a[1], env)
    if h == 'With':
        bindings, body = a
        local = {k: eval_term(v, env) for _, k, v in bindings[1:]}
        return eval_term(body, env | local)
    if h == 'ReplaceAll' and len(a) == 2 and at(a[1], 'Rule'):
        pattern, value = a[1][1:]
        if isinstance(pattern, str):
            target = eval_term(a[0], env)
            return eval_term(target, {pattern: eval_term(value, env)})
    if h == 'Switch':
        subject = eval_term(a[0], env)
        for key, value in zip(a[1::2], a[2::2], strict=True):
            if subject == key:
                return eval_term(value, env)
        raise ValueError(f'non-exhaustive Switch for {subject}')
    if h == 'If':
        return eval_term(a[1] if eval_term(a[0], env) else a[2], env)
    if h == 'Table':
        body, (_, i, lo, hi) = a
        first, last = (eval_term(t, env) for t in (lo, hi))
        if not integer(first) or not integer(last):
            raise ValueError('nonliteral Table bounds')
        return ('List', *(eval_term(body, env | {i: j}) for j in range(int(first), int(last)+1)))
    if h in ('And', 'Or'):
        for t in a:
            v = eval_term(t, env)
            if not isinstance(v, bool):
                raise ValueError(f'unsupported selector: {t}')
            if v == (h == 'Or'):
                return v
        return h == 'And'
    a = [eval_term(t, env) for t in a]
    h = env.get(h, h)
    if callable(h): return h(*a)
    if h == 'Add': return add(*a)
    if h in ('Multiply', 'Dist', 'Star'): return mul(*(a[:2] if h != 'Multiply' else a))
    if h == 'Power': return power(*a)
    if h == 'Log' and a == ['E']: return 1
    if h == 'Total': return add(*a[0][1:])
    if h == 'FreeQ': return free_of(*a)
    if h == 'MemberQ': return a[1] in a[0][1:]
    if h in ('EqQ', 'NeQ'):
        eq = add(a[0], mul(-1, a[1])) == 0
        return eq if h == 'EqQ' else not eq
    if h in ('IntegerQ', 'IntegersQ'): return all(map(integer, a))
    if h == 'ILtQ': return integer(a[0]) and a[0] < a[1]
    if h == 'IGtQ': return integer(a[0]) and a[0] > a[1]
    if h == 'LtQ': return isinstance(a[0], Number) and a[0] < a[1]
    if h == 'GtQ': return isinstance(a[0], Number) and a[0] > a[1]
    if h == 'Not' and isinstance(a[0], bool): return not a[0]
    if h == 'Binomial': return comb(*(int(t) for t in a))
    if h == 'PolynomialQ':
        # The release rule invokes this only for affine angles in this check.
        return any(free_of(e['a'], a[1]) and free_of(e['b'], a[1]) for e in
                   match(('Add', 'a_.', ('Multiply', 'b_.', 'x_')), a[0], {'x': a[1]}))
    if h == 'ExpandTrigReduce': return cos_product(a[0])
    if h in ('Sin', 'Cos', 'Sinh', 'Cosh'): return trig_constant(h, *a)
    return (h, *a)


def blank(p):
    return isinstance(p, str) and p.endswith(('_', '_.'))


def optional(p):
    return blank(p) and p.endswith('_.')


def assume(p, t, env):
    if p == 'x_':
        # The binder has type Symbol. Its value is known before the body match.
        return [env] if t == env['x'] else []
    name = p.rstrip('_.')
    return [env] if name in env and env[name] == t else [] if name in env else [env | {name: t}]


def flat_patterns(h, patterns, ts, env):
    if not patterns:
        if not ts:
            yield env
        return
    p, *ps = patterns
    if blank(p):
        for size in range(1, len(ts)+1):
            for ids in combinations(range(len(ts)), size):
                for e in assume(p, pack(h, (ts[i] for i in ids)), env):
                    yield from flat_patterns(h, ps, tuple(t for i, t in enumerate(ts) if i not in ids), e)
        if optional(p):
            for e in assume(p, DEFAULT[h], env):
                yield from flat_patterns(h, ps, ts, e)
    else:
        for i, t in enumerate(ts):
            for e in match(p, t, env):
                yield from flat_patterns(h, ps, ts[:i]+ts[i+1:], e)


def match(p, t, env):
    if blank(p):
        yield from assume(p, t, env)
        return
    if not isinstance(p, tuple):
        if p == t:
            yield env
        return
    h, *args = p
    if h in ('Add', 'Multiply'):
        ts = t[1:] if at(t, h) else () if t == DEFAULT[h] else (t,)
        # Match literal heads, then bound x; assign the coefficient/remainder last.
        ps = sorted(args, key=lambda v: (blank(v) and v != 'x_', optional(v)))
        yield from flat_patterns(h, ps, ts, env)
        return
    if h == 'Power' and optional(args[1]):
        if at(t, 'Power'):
            for e in match(args[0], t[1], env):
                yield from assume(args[1], t[2], e)
        for e in match(args[0], t, env):
            yield from assume(args[1], 1, e)
        return
    if not isinstance(t, tuple) or len(t) != len(p):
        return
    envs = [env]
    for a, b in zip(p, t, strict=True):
        envs = [result for e in envs for result in match(a, b, e)]
    yield from envs


class Downvalues:
    def __init__(self, rules, trace, *, utilities=None):
        self.rules = [(r.id, freeze(r.pattern[1]), freeze(r.result), freeze(r.guards)) for r in rules]
        self.trace = trace
        self.utilities = utilities or {}
        self.active = set()
        self.solved = {}

    def solve(self, body, terminal):
        if body in self.solved:
            return self.solved[body]
        if body in self.active:
            raise ValueError(f'cyclic Int: {body}')
        self.active.add(body)
        try:
            if at(body, 'Multiply'):
                const = [a for a in body[1:] if free_of(a, 'x')]
                moving = [a for a in body[1:] if not free_of(a, 'x')]
                if const and moving:
                    return mul(*const, self.solve(mul(*moving), terminal))
            if at(body, 'Add'):
                return add(*(self.solve(s, terminal) for s in body[1:]))
            for key, pattern, rhs, guards in self.rules:
                for env in match(pattern, body, {'x': 'x', **self.utilities}):
                    good = eval_term(guards, env)
                    if good is True:
                        self.trace[key] += 1
                        ans = self.rule_result(key, body, self.resolve(eval_term(rhs, env), terminal))
                        self.solved[body] = ans
                        return ans
                    if good is not False:
                        raise ValueError(f'unknown guard: {guards}')
            ans = terminal(body)
            self.solved[body] = ans
            return ans
        finally:
            self.active.remove(body)

    def rule_result(self, key, body, result):
        return result

    def resolve(self, t, terminal):
        if at(t, 'Int'):
            if t[2] != 'x':
                raise ValueError(f'unknown residual binder: {t[2]}')
            return self.solve(t[1], terminal)
        if at(t, 'Add'):
            return add(*(self.resolve(s, terminal) for s in t[1:]))
        if at(t, 'Multiply'):
            return mul(*(self.resolve(s, terminal) for s in t[1:]))
        return t


def expand_linear(t):
    if at(t, 'Add'):
        return add(*(expand_linear(a) for a in t[1:]))
    if at(t, 'Multiply'):
        acc = [1]
        for a in t[1:]:
            a = expand_linear(a)
            acc = [mul(v, w) for v in acc for w in (a[1:] if at(a, 'Add') else (a,))]
        return add(*acc)
    return t


def cos_product(body):
    """The cosine-power case of Rubi's ExpandTrigReduce utility."""
    terms = {0: Fraction(1)}
    for p in body[1:] if at(body, 'Multiply') else (body,):
        factor, n = p[1:] if at(p, 'Power') else (p, 1)
        if not at(factor, 'Cos') or not integer(n) or n <= 0:
            raise ValueError(f'unsupported ExpandTrigReduce input: {body}')
        arg = factor[1]
        for _ in range(int(n)):
            out = Counter()
            for angle, coef in terms.items():
                out[add(angle, arg)] += coef/2
                out[add(angle, expand_linear(mul(-1, arg)))] += coef/2
            terms = out
    return add(*(mul(c, trig_constant('Cos', a)) for a, c in terms.items()))
