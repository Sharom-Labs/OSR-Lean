"""Independent checks against the vendored formula, not an OSR variant's RHS."""
from functools import lru_cache

import mpmath as mp

import state_rubi_rules as rubi
from range_conditions import key
from range_sampling import Sample, local, state, symbols
from range_statements import ROOT, Unsupported
from rule_coverage_terms import remap, rename
from status_inventory import parse_legacy


class Printed:
    def __init__(self):
        self.lists = {release: rubi.load_tsv_index(ROOT / 'data' / name) for release, name in
                      [(True, 'rubi-release-rules.tsv'), (False, 'rubi-rules.tsv')]}

    @lru_cache(256)
    def statement(self, legacy):
        path, n, release = parse_legacy(legacy)
        src = self.lists[release][path, n][1:]
        # Use the direct v2 reading only. A fallback with altered conditions
        # or a rewritten result is useful in OSR, but isn't the printed test.
        try:
            d = rubi.translate(*src, v2=True)
        except rubi.Unsupported as exc:
            raise Unsupported(f'printed formula: {exc}') from exc
        if d['syntactic'] or d['form_tests'] or d['undecided'] or d['integrability'] or d['heuristics']:
            raise Unsupported('printed formula has unmodeled syntactic or heuristic tests')
        return dict(d, excluded=[], offCutReal=[], offCutComplex=[])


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


def replay(printed, src, sample, real):
    """Replay a local OSR lead in the actual RHS, with independent residual jets."""
    env_fs, t = rebase(src, printed, sample, real)
    env, fs = env_fs
    params, functions = symbols(printed)
    missing = set(params) - env.keys() | (set(functions) - fs.keys())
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
        s = Sample(ps, fs, serial(t), holes)
        if failed := state(d, s, real):
            return 'excluded by printed tests', sorted(failed), s
        k, evidence = local(d, s, real, check_continuity=True)
        if k != 'matches':
            return f'printed {k}', evidence, s
    return 'printed match', evidence, s
