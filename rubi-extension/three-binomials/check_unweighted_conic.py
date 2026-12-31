#!/usr/bin/env python3
"""Check the rational residual and the real chart inverse for both Euler rules."""
import sympy as sp

from check_rubi_agreement import rubi, term, written_rules

x, y = sp.symbols('x y', real=True)
H = sp.S.Half
rules = {name: rubi(src) for name, src in written_rules()
         if name.startswith('UnweightedQuadraticConic')}


def guard(cond, env):
    op, lhs, *rhs = cond
    a = sp.sympify(term(lhs, env))
    if op == 'int':
        return a.is_integer
    b = term(rhs[0], env)
    if op == 'gt':
        return (a-b).is_positive
    if op == 'ne':
        return a != b
    raise ValueError(cond)


work = [(12151, H, 3, -2), (12186, 3*H, -2, -2),
        (12229, -3*H, -2, -2), (12253, -5*H, -2, -2)]
for name, rule in rules.items():
    slope = name.endswith('Slope')
    a, b = (-1, 4) if slope else (4, 1)
    if slope:
        back = (y+1/y)/4
        root = (y-1/y)/2
        points = (sp.Integer(2), -H)
    else:
        back = 4*y/(1-y*y)
        root = 2*(1+y*y)/(1-y*y)
        points = (0, sp.Rational(1, 3))
    assert sp.cancel(root**2-a-b*back**2) == 0
    for ident, p, q, r in work:
        env = dict(a=a, b=b, c=1, d=1, e=3, f=2, p=p, q=q, r=r)
        assert all(guard(c, env) for c in rule['conditions'])
        (k, body), = rule['integrals']
        (subst_key, chart), = rule['substs']
        assert k == subst_key
        residual = term(body, env | {'x': y})
        assert residual.is_rational_function(y), (name, ident, residual)
        pulled_back = root**(2*p)*(1+back**2)**q*(3+2*back**2)**r
        assert sp.cancel(residual - sp.diff(back, y)*pulled_back) == 0, (name, ident)
        g = term(chart, env | {'x': x})
        for point in points:
            assert root.subs(y, point) > 0
            bx = back.subs(y, point)
            assert sp.simplify(g.subs(x, bx)-point) == 0
            assert sp.simplify(term(rule['body'], env | {'x': bx})-pulled_back.subs(y, point)) == 0

print('Unweighted conics: eight rational pullbacks and sixteen exact real chart evaluations passed')
