"""Independent checks against the vendored formula, not an OSR variant's RHS."""
from dataclasses import replace
from fractions import Fraction
from functools import lru_cache

import mpmath as mp

import state_rubi_rules as rubi
from range_conditions import key
from range_sampling import Sample, local, state, symbols
from range_statements import ROOT, Unsupported
from range_values import Function, variables
from rule_coverage_selectors import numerical_inputs
from rule_coverage_terms import remap, rename
from status_inventory import parse_legacy


# Structural readings that parameterize the written expression or evaluate a
# value-preserving program. A free factor or integer quotient witness is not
# the program's actual result, and a dropped global test isn't a certificate.
STRUCTURAL = ('shape: ', 'polynomial in a power: ', 'replacement: ', 'sum: ', 'unevaluated integral: ',
              'function of a term: ', 'nonzero: ', 'sum of integrals: ',
              'piecewise linear: ')


# Wider structural readings are not accepted indiscriminately: some replace a
# printed expression by a corrected one. A DerivativeDivides chart binds its
# quotient to a scalar and supplies the exact multiple of the derivative.
DIVIDES = ("derivative: RUBI's DerivativeDivides[",)
# These readings substitute equal wildcards, normalize an exact arithmetic
# expression, or restore derivative order information lost in the vendor TSV.
EXACT_READINGS = ("equal terms: RUBI's EqQ[", "expansion: RUBI's PolynomialDivide returns an equal term",
                  "factorial: RUBI's z! is Gamma[z + 1]",
                  "proportional terms: RUBI's LinearPairQ[",
                  "function: RUBI's F stands for any function; it is stated as a function metavariable F.",
                  "restated: derivative of a function: the converted rule list lost RUBI's Derivative[")


def numerical_translation(src, legacy=None):
    attempts = [({}, ()), ({'shapes': True}, STRUCTURAL)]
    if legacy:
        attempts.append(({'readings': legacy}, STRUCTURAL + DIVIDES + EXACT_READINGS))
    errors = []
    for kwargs, allowed in attempts:
        try:
            d = rubi.translate(*src, v2=True, numerical_checks=True, **kwargs)
            unsafe = next((note for note in d['shapes'] if not note.startswith(allowed)), None)
            if unsafe is not None:
                raise rubi.Unsupported('structural reading unavailable', unsafe)
            return d
        except rubi.Unsupported as exc:
            text = f'{exc.what}: {exc.detail}' if exc.detail else exc.what
            if text not in errors:
                errors.append(text)
    raise rubi.Unsupported(errors[0], '; after structural reading: '.join(errors[1:]))


class Printed:
    def __init__(self):
        self.lists = {release: rubi.load_tsv_index(ROOT / 'data' / name) for release, name in
                      [(True, 'rubi-release-rules.tsv'), (False, 'rubi-rules.tsv')]}

    @lru_cache(256)
    def statement(self, legacy, allow_selectors=False):
        path, n, release = parse_legacy(legacy)
        return self.statement_at(path, n, release, allow_selectors)

    @lru_cache(256)
    def statement_at(self, path, n, release, allow_selectors=False):
        src = self.lists[release][path, n][1:]
        # No rule-specific correction or extra condition from Lean is used.
        # Only the numerical audit may validate totality on concrete samples.
        relaxed = []
        restricted_program = False
        legacy = f'rubi@{rubi.RELEASE}:{path}:{n}' if release else f'rubi:{path}:{n}'
        try:
            if allow_selectors:
                prepared, relaxed = numerical_inputs(src)
                try:
                    d = numerical_translation(prepared, legacy)
                except rubi.Unsupported as exc:
                    chart, chart_relaxed = numerical_inputs(src, program_charts=True)
                    if chart == prepared:
                        raise
                    try:
                        d = numerical_translation(chart, legacy)
                    except rubi.Unsupported as chart_exc:
                        raise rubi.Unsupported(exc.what, f'{exc.detail}; concrete program chart: {chart_exc}') from chart_exc
                    relaxed = chart_relaxed
                    restricted_program = True
            else:
                d = rubi.translate(*src, v2=True)
        except rubi.Unsupported as exc:
            detail = f': {exc.detail}' if exc.detail else ''
            raise Unsupported(f'printed formula: {exc}{detail}') from exc
        selectors = [d[k] for k in ('syntactic', 'form_tests', 'integrability', 'heuristics', 'options')]
        # Sign/ordering flags record that Rubi's symbolic sign heuristic need
        # not agree with the actual ordered value; clauses still contain the
        # mathematical comparison. Refuse readings that drop any other test.
        signs = {'PosQ', 'NegQ', 'GtQ', 'GeQ', 'LtQ', 'LeQ'}
        def sign(test):
            return test[1][0] in signs if test[0] == 'Not' else test[0] in signs
        if d['undecided'] and (not allow_selectors or not all(map(sign, d['undecided']))):
            raise Unsupported(f'undecided mathematical test: {d["undecided"]!r}')
        omitted = relaxed + [test for group in selectors for test in group] + d['undecided']
        if omitted and not allow_selectors:
            raise Unsupported('printed formula has unmodeled syntactic or heuristic tests')
        # The structured FunctionOfQ reading exposes a concrete composition,
        # but Rubi's syntactic recognizer need not accept that composition.
        omitted += [note for note in d['shapes'] if note.startswith(('function of a term: ', *DIVIDES, EXACT_READINGS[-1]))]
        return dict(d, excluded=[], offCutReal=[], offCutComplex=[], omitted_selectors=omitted,
                    restricted_program=restricted_program)


def rebase(src, dst, sample, real):
    """Align the parameter roles, never just assume equal names mean equal roles."""
    env, t = sample.at_precision(src, real)
    origin = src['x'], src['body']
    target = dst['x'], dst['body']
    if origin != target and origin[0] == target[0] and key(origin[1]) == key(target[1]):
        origin = target
    names, functions = rename(origin, target)
    return remap(env, sample.functions, names, functions, real), t


def serial(z):
    """Keep ordinary rational assignments exact when resampling at another precision."""
    from range_values import fraction
    def scalar(x):
        q = fraction(x)
        return str(q) if q is not None else mp.nstr(x, mp.mp.dps)
    return [mp.nstr(mp.re(z), mp.mp.dps), mp.nstr(mp.im(z), mp.mp.dps)] if mp.im(z) else scalar(mp.re(z))


def rational_argument(e, params):
    """Evaluate a substituted rational argument exactly, before truncating it."""
    try:
        if e[0] == 'int':
            return Fraction(e[1])
        if e[0] == 'var':
            return Fraction(params[e[1]])
        if e[0] == 'app1' and e[1] == 'neg':
            return -rational_argument(e[2], params)
        if e[0] == 'app2' and e[1] in ('add', 'sub', 'mul', 'div'):
            a, b = (rational_argument(t, params) for t in e[2:])
            match e[1]:
                case 'add': return a + b
                case 'sub': return a - b
                case 'mul': return a * b
                case 'div': return a / b
        if e[0] == 'pow':
            a, b = (rational_argument(t, params) for t in e[1:])
            if b.denominator == 1 and abs(b) <= 32:
                return a ** int(b)
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        pass
    raise Unsupported(f'cannot determine the written IntPart/FracPart of {e!r} as a rational number')


def bind_integer_parts(d, sample):
    """Use Rubi's split for concrete rational orders, not an arbitrary integer witness."""
    if not d.get('integer_parts'):
        return sample
    fs = dict(sample.functions)
    for name, expr in d['integer_parts']:
        fs[name] = int(rational_argument(expr, sample.params))
    return replace(sample, functions=fs)


def replay(printed, src, sample, real):
    """Replay a local OSR lead in the actual RHS, with independent residual jets."""
    env_fs, t = rebase(src, printed, sample, real)
    env, fs = env_fs
    params, functions = symbols(printed)
    functions = set(functions) - {k for k, _ in printed.get('integer_parts', ())}
    params = set(params)
    for name in functions & fs.keys():
        f = fs[name]
        if isinstance(f, Function):
            params |= variables(f.body) - {f.x}
    missing = set(params) - env.keys() | (functions - fs.keys())
    if missing:
        raise Unsupported(f'missing parameter correspondence: {", ".join(sorted(missing))}')
    ps = {p: serial(env[p]) for p in params}
    fs = {f: fs[f] for f in functions}
    d = printed
    for i in range(len(d['integrals']) + 1):
        # Test the zero anchor and each basis vector, not a single line of
        # anchor values. Otherwise variable coefficients of different
        # primitives can cancel each other in every trial.
        holes = {h: str(int(i == j)) for j, (h, _) in enumerate(d['integrals'], 1)}
        s = bind_integer_parts(d, Sample(ps, fs, serial(t), holes))
        if failed := state(d, s, real):
            return 'excluded by printed tests', sorted(failed), s
        k, evidence = local(d, s, real, check_continuity=True)
        if k != 'matches':
            return f'printed {k}', evidence, s
    return 'printed match', evidence, s
