#!/usr/bin/env python3
"""Check the written quotients and the two released continuation paths."""
import csv
from itertools import product
from pathlib import Path
import re

import mpmath as m

ROOT = Path(__file__).resolve().parents[2]
m.mp.dps = 45
NORMALIZER = re.compile(
    r'\(\* integration\.rubiExtension\d+_07Normalize\w+ \*\)\n'
    r'Int\[[^\n]*?\n  With\[\{normalized=([^}]+)\}, \(([^\n]*)/normalized\)\*Int\[', re.S
)


def check_written_quotients():
    functions = dict(Sin=m.sin, Cos=m.cos, Tan=m.tan, Cot=m.cot, Sec=m.sec, Csc=m.csc,
                     Sinh=m.sinh, Cosh=m.cosh, Tanh=m.tanh, Coth=m.coth, Sech=m.sech, Csch=m.csch)
    pars = dict(d=m.mpf('0.23'), e=m.mpf('0.71'), p=m.mpf('0.37'), q=m.mpf('-0.81'), f=2, g=3)

    def compile_angle(text):
        assert re.fullmatch(r'[a-zA-Z0-9+*^()\[\].-]+', text)
        return compile(text.replace('[', '(').replace(']', ')').replace('^', '**'), '<angle>', 'eval')

    count = 0
    for name, t in product(('4.7', '6.7'), (m.mpf('0.37'), m.mpc('0.2', '0.4'))):
        text = (ROOT / 'rubi-extension' / f'{name}.m').read_text()
        for den, num in NORMALIZER.findall(text):
            dest, orig = compile_angle(den), compile_angle(num)

            def quotient(x):
                args = functions | pars | {'x': x}
                return eval(orig, {'__builtins__': {}}, args) / eval(dest, {'__builtins__': {}}, args)

            if name == '6.7' and '(-Sinh[' in den:
                # Use the negative scale appearing in the actual reflected guard.
                pars['f'], pars['g'] = -2, -3
            else:
                pars['f'], pars['g'] = 2, 3
            # Never differentiate exactly on a principal cut in this check.
            if t.imag == 0 and (pars['f'] < 0 or '(-Sinh[' in den):
                t = m.mpc(t, '0.2')
            assert abs(m.diff(quotient, t)) < m.mpf('1e-35'), (name, den, num)
            count += 1
    assert count == 116, count
    return count


def check_released_continuations():
    with (ROOT / 'data/rubi-release-rules.tsv').open() as f:
        rules = list(csv.DictReader(f, delimiter='\t'))

    def rule(section, n):
        return next(r for r in rules if any(s.startswith(section + ' ') for s in r['section'].split('/'))
                    and r['section'].split('/')[-1].startswith(section + ' ') and r['rule'] == str(n))

    circular = rule('4.7.7', 9)
    assert 'Not[IntegerQ[n]]' in circular['conditions']
    assert 'Sin[' not in circular['result'].split('Int[', 1)[1]
    gauss = rule('2.3', 68)
    assert 'Not[IntegerQ[p]]' in gauss['conditions']
    assert 'Hypergeometric2F1[' in gauss['result'] and 'Int[' not in gauss['result']
    affine = rule('2.3', 9)
    assert affine['pattern'] == 'Int[Power[F_, Add[a., Multiply[b., Add[c., Multiply[d., x_]]]]], x_symbol]'
    assert 'Log[F]' in affine['result'] and 'Int[' not in affine['result']


if __name__ == '__main__':
    print(f'{check_written_quotients()} normalization quotients checked')
    check_released_continuations()
    print('released continuation shapes checked for 73212 and 73228')
