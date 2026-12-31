"""Rubi utilities used by the literal Part 2 release replay.

These evaluate the subset reached by the audited release rules; they do not
integrate any expressions. Unrecognized arguments are rejected rather than
normalized with an extra integration rule.
"""
from math import comb

from rubi_extension_reciprocal import ID as RECIPROCAL_ID
from rubi_extension_match import Downvalues, add, at, eval_term, expand_linear, free_of, integer, match, mul, power


class OpenResidual(ValueError):
    pass


def affine(u, x):
    p = ('Add', 'a_.', ('Multiply', 'b_.', 'x_'))
    return next((e for e in match(p, expand_linear(u), {'x': x})
                 if free_of(e['a'], x) and free_of(e['b'], x) and e['b'] != 0), None)


def d_linear(u, x):
    env = affine(u, x)
    if env is None:
        raise OpenResidual(f'nonlinear or stationary derivative: {u}')
    return env['b']


def deactivate(u, x, check=False):
    """The one-angle path of DeactivateTrigAux and UnifyInertTrigFunction."""
    f, n = u[1:] if at(u, 'Power') else (u, 1)
    allowed = ('Sec', 'Csc', 'Tan', 'Cot')
    suitable = (isinstance(f, tuple) and len(f) == 2 and f[0] in allowed
                and integer(n) and affine(f[1], x) is not None)
    if check:
        return suitable
    if not suitable:
        raise OpenResidual(f'unsupported DeactivateTrig input: {u}')
    head, angle = f
    if head == 'Sec':
        head, angle = 'Csc', add(angle, mul(power(2, -1), 'Pi'))
    if head == 'Cot':
        head, angle = 'Tan', expand_linear(add(mul(power(2, -1), 'Pi'), mul(-1, angle)))
    return power((head.lower(), angle), n)


def remove_content(u, x):
    # RemoveContent does nothing for a single cosine with an affine argument.
    if at(u, 'Cos') and affine(u[1], x) is not None:
        return u
    raise OpenResidual(f'unsupported RemoveContent input: {u}')


def expand_integrand(body, x):
    # Integer polynomial obtained by the single-angle cotangent substitution.
    if body == 1 or body == add(1, power(x, 2)):
        return body
    if at(body, 'Power') and body[1] == add(1, power(x, 2)) and integer(body[2]) and body[2] > 0:
        n = int(body[2])
        return add(*(mul(comb(n, j), power(x, 2*j)) for j in range(n+1)))
    # IntegrationUtilityFunctions.m's expansion of two affine binomials in the
    # same exponential. With w=1+σz, the numerator 1−σz is 2−w. There is no
    # new Int step in this utility; §4.7.7 #11/#12 calls it on the ratio.
    if at(body, 'Multiply'):
        factors = list(body[1:])
        for denominator in factors:
            if not (at(denominator, 'Power') and integer(denominator[2]) and denominator[2] < 0):
                continue
            w, n = denominator[1], -int(denominator[2])
            if not (at(w, 'Add') and len(w) == 3 and w[1] == 1):
                continue
            z = w[2][2] if at(w[2], 'Multiply') and w[2][1] == -1 and len(w[2]) == 3 else w[2]
            if not (at(z, 'Power') and z[1] == 'E' and affine(z[2], x) is not None):
                continue
            numerator = power(add(1, mul(-1, w[2])), n)
            if numerator not in factors:
                continue
            rest = [f for f in factors if f not in (denominator, numerator)]
            return add(*(mul(*rest, comb(n, j)*2**(n-j)*(-1)**j, power(w, j-n)) for j in range(n+1)))
    raise OpenResidual(f'unsupported ExpandIntegrand input: {body}')


class ReleaseReplay(Downvalues):
    def __init__(self, rules, trace):
        super().__init__(rules, trace, utilities={
            'LinearQ': lambda u, x: affine(u, x) is not None,
            'D': d_linear, 'ExpandIntegrand': expand_integrand,
            'RemoveContent': remove_content, 'DeactivateTrig': deactivate,
            'FunctionOfTrigOfLinearQ': lambda u, x: deactivate(u, x, check=True),
        })
        self.reciprocal = next((entry[1:] for entry in self.rules if entry[0] == RECIPROCAL_ID), None)
        self.rules = [entry for entry in self.rules if entry[0] != RECIPROCAL_ID]

    def rule_result(self, key, body, result):
        if self.reciprocal and key in ('release:4.7.7#22', 'release:4.7.7#24'):
            pattern, rhs, guard = self.reciprocal
            for env in match(pattern, body, {'x': 'x'}):
                if eval_term(guard, env) is True:
                    # A replay node, not an additional Rubi or Lean head.
                    return ('GaussChartChoice', result, eval_term(rhs, env))
        return result

    def resolve(self, t, terminal):
        if at(t, 'Subst'):
            _, body, x, arg = t
            if x != 'x':
                raise OpenResidual(f'unsupported Subst binder: {x}')
            return eval_term(self.resolve(body, terminal), {x: arg})
        return super().resolve(t, terminal)
