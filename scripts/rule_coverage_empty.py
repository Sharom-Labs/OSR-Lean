"""Small exact sign certificates for empty real condition sets."""
from range_values import freeze

NEG, ZERO, POS = -1, 0, 1
ALL = frozenset((NEG, ZERO, POS))
TESTS = {'eq': {ZERO}, 'ne': {NEG, POS}, 'gt': {POS}, 'ge': {POS, ZERO}}


def signs(e, known):
    if e in known:
        return known[e]
    if e[0] == 'int':
        return {(e[1] > 0) - (e[1] < 0)}
    if e[:2] == ('app1', 'neg'):
        return {-s for s in signs(e[2], known)}
    if e[0] == 'pow' and e[2][0] == 'int' and e[2][1]:
        n = e[2][1]
        # Do not infer anything about the value at a pole.
        return {s if n % 2 else abs(s) for s in signs(e[1], known) if n > 0 or s}
    if e[0] == 'app2' and e[1] in ('mul', 'div', 'add', 'sub'):
        a, b = (signs(t, known) for t in e[2:])
        if e[1] == 'div':
            b = b - {ZERO}
        if e[1] in ('mul', 'div'):
            return {s*t for s in a for t in b}
        if e[1] == 'sub':
            b = {-s for s in b}
        return {u for s in a for t in b for u in (ALL if s*t < 0 else (s or t,))}
    return ALL


def empty_real(conditions):
    """Return the exact incompatible constraints, not a failed search."""
    def conjuncts(cs):
        for c in cs:
            if c[0] == 'and':
                yield from conjuncts(c[1:])
            else:
                yield c

    facts = {}
    tests = [c for c in conjuncts(freeze(conditions)) if c[0] in TESTS]
    for kind, a, b in tests:
        if a == ('int', 0):
            a, b, allowed = b, a, {-s for s in TESTS[kind]}
        else:
            allowed = TESTS[kind]
        if b == ('int', 0) and a[0] == 'var':
            facts.setdefault(a, []).append(((kind, a, b) if allowed == TESTS[kind] else (kind, b, a), allowed))
    known = {e: ALL.intersection(*(s for _, s in fs)) for e, fs in facts.items()}
    for e, ss in known.items():
        if not ss:
            return {'incompatible variable guards': [c for c, _ in facts[e]]}
    from range_values import variables
    for test in tests:
        kind, a, b = test
        ss = signs(('app2', 'sub', a, b), known)
        if not ss & TESTS[kind]:
            used = variables(test)
            return {'impossible real comparison': test, 'possible signs of left minus right': sorted(ss),
                    'variable guards': [c for e, fs in facts.items() if e[1] in used for c, _ in fs]}
    return None
