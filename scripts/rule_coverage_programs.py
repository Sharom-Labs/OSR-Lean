"""Exact, restricted readings of printed Rubi programs for the numerical audit."""
from rubi_shapes import heads, names, rewrite, walk
from rubi_state.terms import subst_term


def sum_index(t):
    if (isinstance(t, list) and t[:1] == ['Sum'] and len(t) == 3 and
            isinstance(t[2], list) and t[2][:1] == ['List'] and len(t[2]) == 4 and isinstance(t[2][1], str)):
        return t[2][1]
    return None


def free_local(t, name):
    if not isinstance(t, list):
        return t == name
    if sum_index(t) == name:
        return any(free_local(a, name) for a in t[2][2:])
    return any(free_local(a, name) for a in t)


def locally_initialized_module(t):
    """Inline single-assignment locals; leave the Sum indices lexical."""
    if t[:1] != ['Module'] or len(t) != 3 or not isinstance(t[1], list) or t[1][:1] != ['List']:
        return t
    body = t[2]
    local, initial = set(), []
    for decl in t[1][1:]:
        if isinstance(decl, str):
            name, val = decl, None
        elif isinstance(decl, list) and decl[:1] == ['Set'] and len(decl) == 3 and isinstance(decl[1], str):
            name, val = decl[1:]
        else:
            return t
        if name in local:
            return t
        local.add(name)
        if val is not None:
            initial.append((name, val))
    indexed = {k for z in walk(body) if (k := sum_index(z)) is not None}
    if indexed - local or any(heads(v) & {'Int', 'IntHide', 'Subst', 'Sum'} for _, v in initial):
        return t
    if isinstance(body, list) and body[:1] == ['CompoundExpression'] and len(body) >= 3:
        for assignment in body[1:-1]:
            if (not isinstance(assignment, list) or assignment[:1] != ['Set'] or len(assignment) != 3 or
                    not isinstance(assignment[1], str) or assignment[1] not in local):
                return t
            initial.append(tuple(assignment[1:]))
        body = body[-1]
    if heads(body) & {'Module', 'With', 'Block', 'Set', 'SetDelayed', 'CompoundExpression'}:
        return t
    env = {}
    for name, val in initial:
        if name in env or name in indexed:
            return t
        rhs = subst_term(val, env)
        if (names(rhs) & local) - indexed:
            return t
        env[name] = rhs
    # An indexed RHS is a symbolic summand. Inline it only into the scope
    # of that index, not into an ordinary expression or a sum's bounds.
    def inline(u, scope=frozenset()):
        if isinstance(u, str) and u in env:
            v = env[u]
            if any(free_local(v, k) and k not in scope for k in indexed):
                raise ValueError('summation local used outside its index')
            return v
        if not isinstance(u, list):
            return u
        if (k := sum_index(u)) is not None:
            return ['Sum', inline(u[1], scope | {k}), ['List', k, *(inline(a, scope) for a in u[2][2:])]]
        return [u[0], *(inline(a, scope) for a in u[1:])]
    try:
        body = inline(body)
    except ValueError:
        return t
    return t if any(free_local(body, k) for k in local) else body


def finite_program(result, x):
    """Combine a finite sum of primitives and read Rt on the exact unit-root chart."""
    if not isinstance(result, list) or 'Sum' not in heads(result):
        return result, []
    flat = locally_initialized_module(result)
    if heads(flat) & {'Module', 'With', 'Block', 'CompoundExpression'}:
        return result, []
    guards = []

    def constrain(u):
        if not isinstance(u, list):
            return u
        if u[:1] in (['Numerator'], ['Denominator']) and len(u) == 2 and u[1] == 1:
            return 1
        if u[:1] == ['Rt'] and len(u) == 3 and not (names(u) & {x, *indices}):
            guards.extend([['EqQ', u[1], 1], ['IGtQ', u[2], 0]])
            return 1
        return u

    def integrand(u):
        if not isinstance(u, list):
            return None
        if u[:1] == ['Int'] and len(u) == 3 and u[2] == x:
            return u[1]
        if u[:1] == ['Add']:
            arms = [integrand(a) for a in u[1:]]
            if arms and all(a is not None for a in arms):
                return ['Add', *arms]
        return None

    def linearize(u):
        if sum_index(u) is not None and (v := integrand(u[1])) is not None:
            return ['Int', ['Sum', v, u[2]], x]
        return u

    indices = {k for u in walk(flat) if (k := sum_index(u)) is not None}
    flat = rewrite(rewrite(flat, constrain), linearize)
    return flat, [g for j, g in enumerate(guards) if g not in guards[:j]]


def binary_log_chart(t):
    """Log[2, u]=1 exactly when u=2, a valid fibre of IGtQ[Log[2,u],0]."""
    if (isinstance(t, list) and t[:1] == ['IGtQ'] and len(t) == 3 and t[2] == 0 and
            isinstance(t[1], list) and t[1][:2] == ['Log', 2] and len(t[1]) == 3):
        return ['EqQ', t[1][2], 2]
    return t
