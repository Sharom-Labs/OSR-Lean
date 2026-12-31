"""Three-binomial rule fields use explicit Lean constructors and helpers."""
from rubi_extension_forms import RecordForm
from rubi_extension_lean_fields import canonical

SECTIONS = ('1.1.2.5.m', '1.1.2.6.m')


def complex_cuts(rule, result):
    if not rule.name.endswith('ThreeBinomialPoleComplex'):
        return ()
    # The roots of the two quotients in front of the new integral jump on their own cuts.
    cuts = []

    def quotients(t):
        if not isinstance(t, tuple):
            return
        if t[:2] == ('.app2', '.root') and t[2][:2] == ('.app2', '.mul') and any(
                u[0] == '.pow' and u[2] == ('.int', -1) for u in t[2][2:]):
            cuts.append(canonical(t[2]))
        for u in t:
            quotients(u)

    quotients(result)
    if len(cuts) != 2:
        raise ValueError(f'{rule.id}: expected two roots of quotients in the result')
    return tuple(cuts)


FORM = RecordForm(pattern_domain=False, constructor_fields=True, complex_cuts=complex_cuts)
