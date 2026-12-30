#!/usr/bin/env python3
"""Synchronize the extension's Lean rule declarations with the Rubi source."""
from __future__ import annotations

import argparse
import csv
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from rubi_restated import term
from rubi_state.lean_terms import ff, lean_cond, lean_expr, lean_str
from rubi_state.rule_translation import translate

SECTION = ROOT / 'OSR/RubiExtension/Chapter03/Section03_04'
OUT = SECTION / 'Stated.lean'


def pattern(s):
    # The shared infix reader has no syntax for typed or optional blanks.
    assert s.endswith(',x_Symbol]')
    s = s.removesuffix(',x_Symbol]') + ',x]'
    s = re.sub(r'([A-Za-z][A-Za-z0-9]*)_\.', r'\1OptionalBlank_', s)

    def restore(t):
        if t == "x":
            raise ValueError("Use a pattern blank for x in the integrand: " + s)
        if isinstance(t, list):
            return [restore(u) for u in t]
        if isinstance(t, str) and t.endswith('OptionalBlank_'):
            return t.removesuffix('OptionalBlank_') + '_.'
        return t

    head, body, binder = term(s)
    assert (head, binder) == ("Int", "x")
    return [head, restore(body), binder]


def explicit_sets(s):
    """Use the translator's FullForm spelling for local assignments."""
    assignments = list(re.finditer(r'\b([A-Za-z][A-Za-z0-9]*)\s*=\s*', s))
    for match in reversed(assignments):
        depth = 0
        for end in range(match.end(), len(s)):
            c = s[end]
            if depth == 0 and c in ',}':
                break
            if c in '([{':
                depth += 1
            elif c in ')]}':
                depth -= 1
        else:
            raise ValueError('unterminated local assignment')
        s = s[:match.start()] + f'Set[{match[1]},{s[match.end():end]}]' + s[end:]
    return s


def translate_file(path):
    text = path.read_text()
    parts = re.split(r'\(\* (integration\.rubiExtension\w+) \*\)', text)
    assert ':=' not in parts[0]
    for key, block in zip(parts[1::2], parts[2::2], strict=True):
        block = re.sub(r'\(\*.*?\*\)', '', block, flags=re.S)
        lhs, rhs = block.split(':=')
        rhs, guards = rhs.split('/;')
        rhs = explicit_sets(rhs)
        conditions = ['List', *(term(c.strip()) for c in guards.split('&&'))]
        # The released table uses its short names for inverse functions.
        rhs = re.sub(r'\bArc(Sinh|Tanh)\[', lambda m: {'Sinh': 'Asinh[', 'Tanh': 'Atanh['}[m[1]], rhs)
        yield key, translate(ff(pattern(lhs.strip())), ff(conditions), ff(term(rhs.strip())), v2=True)


def bracket(items):
    return '[' + ', '.join(items) + ']'


def has_head(e, sym):
    if not isinstance(e, (tuple, list)):
        return False
    return (len(e) >= 2 and e[0] == 'head' and e[1] == sym) or any(has_head(x, sym) for x in e)


def declaration(key, d, row, priority):
    name = key.split('.')[1]
    holes = bracket(f'({lean_str(h)}, {lean_expr(e)})' for h, e in d['integrals'])
    guards = bracket(map(lean_cond, d['conditions']))
    indep = bracket(map(lean_str, d['independent']))
    assert not d['undecided'], (key, d['undecided'])
    heads = [name for sym, name in [('nums1#i', 'imaginaryUnit'), ('rubi1#PolyLog', 'polyLog')]
             if any(has_head(e, sym) for e in (d['body'], d['result'], d['integrals']))]
    return f'''/-- {row['gap']}. -/
noncomputable def {name} : CalculusRule where
  id := {lean_str(key)}
  shape := .{d['shape']}
  x := {lean_str(d['x'])}
  body := {lean_expr(d['body'])}
  result := {lean_expr(d['result'])}
  integrals := {holes}
  independent := {indep}
  conditions := {guards}
  priority := {priority}
  description := {lean_str(row['gap'])}
  provenance := {{ method := .derived, sources := [] }}

/-- Registered meanings of the heads in this rule. -/
noncomputable def {name}.heads : List OSR.HeadSemantics := {bracket(f'OSR.Heads.{h}' for h in heads)}
'''


def has_variable(e, name):
    return isinstance(e, tuple) and (e == ('var', name) or any(has_variable(u, name) for u in e[1:]))


def expanded(e, ty, dom, shift, point):
    """Read translated arithmetic in the named field, retaining x's integer powers."""
    kind = e[0]
    if kind == 'var':
        name = e[1]
        if name == 'm':
            return f'((j : {ty}) + ({shift}))'
        if name == 'x':
            return point
        if name in ('u', 'v'):
            return f'(d * ({"f" if name == "u" else "g"} : {ty}))'
        if name in ('f', 'g'):
            return f'({name} : {ty})'
        if name.startswith('I'):
            return f'({name} {point})'
        return name
    if kind == 'int':
        return f'({e[1]} : {ty})'
    if kind == 'app1':
        head = {
            'ln': ('Real.log', 'Complex.log'),
            'exp': ('Real.exp', 'Complex.exp'),
            'arcsinh': ('Real.arsinh', 'ComplexFunctions.arcsinh'),
            'arctanh': ('Real.artanh', 'ComplexFunctions.arctanh'),
        }[e[1]][dom == 'complex']
        return f'({head} {expanded(e[2], ty, dom, shift, point)})'
    if kind == 'head' and e[1] == 'nums1#i':
        assert dom == 'complex' and not e[2]
        return 'Complex.I'
    if kind == 'head' and e[1] == 'rubi1#PolyLog':
        n, z = (expanded(u, ty, dom, shift, point) for u in e[2])
        return f'(Heads.{dom}PolyLog {n} {z})'
    if kind == 'app2':
        if e[1] == 'root' and e[3] == ('int', 2):
            head = 'Real.sqrt' if dom == 'real' else 'ComplexFunctions.sqrt'
            return f'({head} {expanded(e[2], ty, dom, shift, point)})'
        op = {'add': '+', 'mul': '*'}[e[1]]
        return f'({expanded(e[2], ty, dom, shift, point)} {op} {expanded(e[3], ty, dom, shift, point)})'
    if kind == 'pow':
        base = expanded(e[1], ty, dom, shift, point)
        if e[2][0] == 'int':
            n = e[2][1]
            if n == -1:
                return f'({base})⁻¹'
            assert n >= 0
            return f'({base} ^ ({n} : ℕ))'
        if e[1] == ('var', 'x') or has_variable(e[2], 'm'):
            def degree(t):
                if t == ('var', 'm'):
                    return 1, shift
                if t[0] == 'int':
                    return 0, t[1]
                op = t[1]
                a, b = degree(t[2])
                c, d = degree(t[3])
                if op == 'add':
                    return a+c, b+d
                assert op == 'mul' and a*c == 0
                return a*d+b*c, b*d
            n, k = degree(e[2])
            if n == 0:
                return f'({base} ^ ({k} : ℤ))'
            assert n == 1
            tag = 'j' if not k else '(j+1)' if k == 1 else '(j-1)'
            assert -1 <= k <= 1
            return f'({base} ^ {tag})'
        return f'(PowerExtension.{dom}.pow {base} {expanded(e[2], ty, dom, shift, point)})'
    raise AssertionError(e)


def terminal_declaration(key, d, dom):
    name = key.split('.')[1]
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    P = f'PowerExtension.{dom}'
    q = f'quadratic (f : {ty}) (g : {ty}) x'
    real = dom == 'real'
    even = 'Arcsinh' in name
    exterior = name.endswith('ExteriorArcsinhBase')
    outward = name.endswith('Outward')
    guard = '0 < g' if even or outward else 'g < 0'
    fguard = 'f < 0' if exterior else '0 < f'
    if exterior and not real:
        guard = 'g ≠ 0'
    aperture = f'logArgument {P} c d (f : {ty}) (g : {ty}) p x'
    if real:
        source = f'0 < {aperture}'
        quadratic_guard = f'0 < {q}'
    else:
        source = f'{aperture} ∈ Complex.slitPlane'
        quadratic_guard = f'{q} ∈ Complex.slitPlane'
    hx = '' if even else f' (hx : x ≠ 0)'
    if exterior:
        h = ('rubiExtension03_04ExteriorArcsinhQuadratic_holds_real a b c d f g p x hf hg hQ hD hW' if real else
             'rubiExtension03_04ExteriorArcsinhQuadratic_holds_complex a b c d g p x f hf hQ hD hW')
        more = ''
        equivalence = ''
    elif even:
        h = ('rubiExtension03_04ArcsinhBase_holds_real a b c d f g p x hf hg hD hW' if real else
             'rubiExtension03_04ArcsinhBasePositiveQuadratic_holds_complex a b c d p x f g hf hg hQ hD hW')
        more = ''
        equivalence = ''
    else:
        if real:
            neq = 'hg.ne\'' if outward else 'hg.ne'
            h = f'rubiExtension03_04ArctanhBase_holds_real a b c d f g p x hf {neq} hx hQ hD hW'
            gsign = 'hg' if outward else '(not_lt_of_gt hg)'
            equivalence = f' [ite_eq_{"left" if outward else "right"} {gsign}] at h'
            more = ''
        else:
            y = f'ComplexFunctions.sqrt ({q}) / ComplexFunctions.sqrt f'
            w = f'({y})⁻¹' if outward else y
            more = f'    (hA : FieldInterpretation.complex.fnDefined .arctanh ({w}))\n'
            neq = 'hg.ne\'' if outward else 'hg.ne'
            h = ('rubiExtension03_04ArctanhBasePositiveQuadratic_holds_complex a b c d g p x f '
                 f'{str(outward).lower()} hf (Complex.ofReal_ne_zero.2 {neq}) hx hQ hD hW hA')
            equivalence = ''
    invoke = f'  have h := {h}\n'
    if equivalence:
        invoke += f'  simp only{equivalence}\n'
    return f'''theorem {name}_translated_{dom}
    (a b c d p x : {ty}) (f g : ℝ) (hf : {fguard}) (hg : {guard}){hx}
    (hQ : {quadratic_guard})
    (hD : {P}.powDefined (d * ({q})) p)
    (hW : {source})
{more}    : HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
  have align (t : {ty}) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
{invoke}  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
'''


def simple_pole_declaration(key, d, dom):
    name = key.split('.')[1]
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    P = f'PowerExtension.{dom}'
    source = f'logArgument {P} c 1 f g p x'
    aperture = f'0 < {source}' if dom == 'real' else f'{source} ∈ Complex.slitPlane'
    if name.endswith('DoubleLogRoot'):
        params = f'(a b c g p e h x : {ty})'
        guard = '(he : e ≠ 0) (hh : h ≠ 0)'
        source = f'logArgument {P} c 1 0 g p x'
        aperture = f'0 < {source}' if dom == 'real' else f'{source} ∈ Complex.slitPlane'
        if dom == 'real':
            chart = '    (ha : e+h*x ≠ 0)\n'
            args = 'a b c g p e h x he hh ha hD hW'
        else:
            chart = ('    (ha : (x-(-e/h)).re ≠ 0)\n'
                     '    (hz : ((x-(-e/h))/(-(-e/h))).re ≠ 1)\n')
            args = 'a b c g p e h x he hh ha hz hD hW'
    elif name.endswith('AtRoot'):
        params = f'(a b c f g p e h x : {ty}) (he : e ≠ 0) (hh : h ≠ 0)'
        guard = f'(hf : quadratic f g (-e/h) = 0)'
        if dom == 'real':
            chart = ''
            args = 'a b c f g p e h x he hh hf hD hW'
        else:
            chart = ('    (ha : (x-(-e/h)).re ≠ 0)\n'
                     '    (hz : ((x-(-e/h))/(-(-e/h)-(-e/h))).re ≠ 1)\n')
            args = 'a b c f g p e h x he hh hf ha hz hD hW'
    else:
        guard = (f'(hg : g ≠ 0) (hh : h ≠ 0) (hr : 0 < -f/g)\n'
                 f'    (hsep : quadratic (f : {ty}) (g : {ty}) (-e/h) ≠ 0)')
        if dom == 'real':
            params = '(a b c f g p e h x : ℝ)'
            chart = '    (ha : e+h*x ≠ 0)\n'
            args = 'a b c f g p e h x hg hh hr hsep ha hD hW'
        else:
            params = '(a b c p e h x : ℂ) (f g : ℝ)'
            r = 'ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))'
            chart = (f'    (ha : (x-(-e/h)).re ≠ 0)\n'
                     f'    (hz₁ : ((x-(-e/h))/({r}-(-e/h))).re ≠ 1)\n'
                     f'    (hz₂ : ((x-(-e/h))/(-{r}-(-e/h))).re ≠ 1)\n')
            args = 'a b c p e h x f g hg hh hr hsep ha hz₁ hz₂ hD hW'
    constant = '0' if name.endswith('DoubleLogRoot') else 'f'
    return f'''theorem {name}_translated_{dom}
    {params} {guard}
{chart}    (hD : {P}.powDefined (quadratic ({constant} : {ty}) (g : {ty}) x) p) (hW : {aperture})
    : HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
  have hp := {name}_holds_{dom} {args}
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp
'''


def affine_parts_declaration(key, d, dom):
    name = key.split('.')[1]
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    P = f'PowerExtension.{dom}'
    source = f'logArgument {P} c 1 f g p x'
    aperture = (f'0 < {source}' if dom == 'real' else f'{source} ∈ Complex.slitPlane')
    (hole, integrand), = d['integrals']
    return f'''theorem {name}_translated_{dom}
    (a b c f g p e h x : {ty}) (j : ℤ) (hx : e+h*x ≠ 0 ∨ 0 ≤ j)
    (hh : h*((j : {ty})+1) ≠ 0)
    (hD : {P}.powDefined (quadratic f g x) p) (hW : {aperture})
    ({hole} : {ty} → {ty}) (hU : HasDerivAt {hole} {expanded(integrand, ty, dom, 0, 'x')} x)
    : HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
  have h := {name}_holds_{dom} a b c f g p e h x j hx hh hD hW {hole}
  have hp := h (by
    convert hU using 1
    simp [quadratic, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp
'''


def paired_declaration(key, d, dom):
    assert dom == 'complex'
    name = key.split('.')[1]
    if name.endswith('ConjugateRoots'):
        r = 'Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ))'
        params = f'''(a b c p e h x : ℂ) (f g : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (hr : 0 < f/g)
    (hsep : quadratic (f : ℂ) (g : ℂ) (-e/h) ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz₁ : (x-(-e/h))/({r}-(-e/h)) ∈ Heads.polyLogPlane)
    (hz₂ : (x-(-e/h))/(-({r})-(-e/h)) ∈ Heads.polyLogPlane)
    (hD : PowerExtension.complex.powDefined (quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane)'''
        args = 'a b c p e h x f g hg hh hr hsep ha hz₁ hz₂ hD hW'
        align = ''
    else:
        circ = name.endswith('CircularArcsinhPair')
        params = ('(a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : g < 0)' if circ else
                  '(a b c d g p x : ℂ) (f : ℝ) (hf : f < 0)')
        params += '''
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)'''
        args = 'a b c d p x f g hf hg hQ hD hW' if circ else 'a b c d g p x f hf hQ hD hW'
        align = '  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring\n'
    rewrite = 'align, ' if align else ''
    return f'''theorem {name}_translated_complex
    {params}
    : HasDerivAt (fun t => {expanded(d['result'], 'ℂ', dom, 0, 't')})
      {expanded(d['body'], 'ℂ', dom, 0, 'x')} x := by
{align}  have h := {name}_holds_complex {args}
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, {rewrite}div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, {rewrite}div_eq_mul_inv] <;> ring_nf <;> simp
'''


def split_reciprocal_declaration(key, d, dom):
    name = key.split('.')[1]
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    (u, eu), (v, ev) = d['integrals']
    return f'''theorem {name}_translated_{dom}
    (a b c d f g p x : {ty}) (hf : f ≠ 0) (hx : x ≠ 0) (hQ : quadratic f g x ≠ 0)
    ({u} {v} : {ty} → {ty})
    (hu : HasDerivAt {u} {expanded(eu, ty, dom, 0, 'x')} x)
    (hv : HasDerivAt {v} {expanded(ev, ty, dom, 0, 'x')} x)
    : HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
  have align (t : {ty}) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := {name}_holds_{dom} a b c d f g p x hf hx hQ {u} {v}
  have hp := h (by simpa [logFactor, logArgument, quadratic, align, div_eq_mul_inv] using hu)
    (by convert hv using 1; simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring)
  convert hp using 1
  · funext t; ring
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv, mul_inv_rev]
'''


def degenerate_declaration(key, d, dom):
    name = key.split('.')[1]
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    P = f'PowerExtension.{dom}'
    real = dom == 'real'
    pole = name.endswith('FirstXOrderPole')
    square = name.endswith('HomogeneousLogSquare')
    f = 'f' if pole else '0'
    q = f'quadratic {f} g x'
    w = f'logArgument {P} c d {f} g p x'
    hW = f'0 < {w}' if real else f'{w} ∈ Complex.slitPlane'
    if pole:
        params = f'(a b c d f g p x : {ty}) (hh : (b*p)*g ≠ 0)'
        h = f'firstOrderResonance_holds_{dom} a b c d f g p x hh hD hW'
        align = f'  have align (t : {ty}) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring\n'
    elif square:
        params = (f'(a b c d g p r x : {ty}) (j : ℤ) (hβ : b*p ≠ 0)\n'
                  f'    (hh : (j : {ty})+1+2*r = 0) (hQ : {P}.powDefined ({q}) r)')
        h = f'homogeneous_log_square_holds_{dom} a b c d g p r x j hh hβ hQ hD hW'
        align = f'  have align (t : {ty}) : (d*g)*t^2 = d*(g*t^2) := by ring\n'
    else:
        params = (f'(a b c d g p r x : {ty}) (j : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)\n'
                  f'    (hh : (j : {ty})+1+2*r ≠ 0) (hQ : {P}.powDefined ({q}) r)')
        h = f'{name}_holds_{dom} a b c d g p r x j hg hx hh hQ hD hW'
        align = f'  have align (t : {ty}) : (d*g)*t^2 = d*(g*t^2) := by ring\n'
    return f'''theorem {name}_translated_{dom}
    {params}
    (hD : {P}.powDefined (d * ({q})) p)
    (hW : {hW})
    : HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
{align}  have h := {h}
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
'''


def proof_declaration(key, d, dom):
    name = key.split('.')[1]
    if name.endswith(('SimplePoleRealRoots', 'SimplePoleAtRoot', 'SimplePoleDoubleLogRoot')):
        return simple_pole_declaration(key, d, dom)
    if name.endswith(('CircularArcsinhPair', 'ExteriorArctanhPair', 'SimplePoleConjugateRoots')):
        return paired_declaration(key, d, dom)
    if name.endswith('SplitReciprocalPole'):
        return split_reciprocal_declaration(key, d, dom)
    if name.endswith('AffinePowerLogParts'):
        return affine_parts_declaration(key, d, dom)
    if name.endswith(('Homogeneous', 'HomogeneousLogSquare', 'FirstXOrderPole')):
        return degenerate_declaration(key, d, dom)
    if name.endswith(('ArcsinhBasePositiveQuadratic', 'ArctanhBaseInward', 'ArctanhBaseOutward', 'ExteriorArcsinhBase')):
        return terminal_declaration(key, d, dom)
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    if name.endswith('LowerXOrder'):
        shift, spec, args, hp = 1, f'(j : ℤ) (hj : 1 ≤ j) (hh : ((j : {ty})+2*(r+1))*g ≠ 0)', 'j hj hh', 'hQ hD hW'
    elif name.endswith('RaiseXOrder'):
        shift, spec, args, hp = -1, f'(j : ℤ) (hj : j ≤ -1) (hx : x ≠ 0) (hh : (j : {ty})*f ≠ 0)', 'j hj hx hh', 'hQ hD hW'
    elif name.endswith('FirstXOrder'):
        shift, spec, args, hp = 0, '(hh : g*(r+1) ≠ 0)', 'hh', 'hQ hD hW'
    elif name.endswith('AtXResonance'):
        shift, spec = 0, f'(j : ℤ) (hj : 1 < j) (hh : 2*(r+1)*f ≠ 0) (hr : (j : {ty})+1+2*r = 0)'
        args, hp = 'j (.inr (by omega)) hh', 'hQ hD hW'
        name = name.removesuffix('AtXResonance')
    elif 'QuadraticOrder' in name:
        shift = 0
        m = '0' if name.endswith('EvenBase') else '(-1)'
        hx = '(.inr (by norm_num))' if m == '0' else '(.inl hx)'
        spec = '' if m == '0' else '(hx : x ≠ 0) '
        spec += f'(hh : (({m} : ℤ) : {ty})+1+2*r ≠ 0)' if 'Lower' in name else '(hh : 2*(r+1)*f ≠ 0)'
        args = f'{m} {hx} hh'
        name = name.removesuffix('EvenBase').removesuffix('ReciprocalBase')
        hp = 'hQ hD hW'
    else:
        raise AssertionError(key)
    name += f'_holds_{dom}'
    aperture = f'0 < logArgument PowerExtension.real c d f g p x' if dom == 'real' else f'logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane'
    residuals = ''.join(f'    (h{h} : HasDerivAt {h} {expanded(e, ty, dom, shift, "x")} x)\n' for h, e in d['integrals'])
    functions = ' '.join(h for h, _ in d['integrals'])
    out = f'''theorem {key.split('.')[1]}_translated_{dom}
    (a b c d f g p r x : {ty}) {spec}
    (hQ : PowerExtension.{dom}.powDefined (quadratic f g x) r)
    (hD : PowerExtension.{dom}.powDefined (d * quadratic f g x) p)
    (hW : {aperture})
'''
    if functions:
        out += f'    ({functions} : {ty} → {ty})\n{residuals}'
    out += f'''    : HasDerivAt (fun t => {expanded(d['result'], ty, dom, shift, 't')})
      {expanded(d['body'], ty, dom, shift, 'x')} x := by
  have align (t : {ty}) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := {name} a b c d f g p r x {args} {hp}{' ' + functions if functions else ''}
'''
    for num, (h, _) in enumerate(d['integrals'], start=1):
        out += f'''  have h{num} := h (by
    convert h{h} using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
'''.replace(':= h (by', f':= {"h" if num == 1 else f"h{num-1}"} (by')
    proof = f'h{len(d["integrals"])}' if functions else 'h'
    if key.endswith('AtXResonance'):
        out += f'''  have he : (j : {ty})+1+2*(r+1) = 2 := by linarith only [hr]\n''' if dom == 'real' else f'''  have he : (j : {ty})+1+2*(r+1) = 2 := by linear_combination hr\n'''
        out += f'  rw [he] at {proof}\n'
    out += f'''  convert {proof} using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
'''
    return out


def proofs(items):
    text = '''module

public import OSR.RubiExtension.Chapter03.Section03_04.ExteriorQuadraticComplex
public import OSR.RubiExtension.Chapter03.Section03_04.CircularQuadraticPair
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogConjugate
public import OSR.RubiExtension.Chapter03.Section03_04.FirstOrderResonance
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogParts
public import OSR.RubiExtension.Chapter03.Section03_04.RationalReciprocalSplit
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogDoubleRoot
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Agreement with the translated Rubi bodies, results, and residuals

The pattern variables `u,v` are written as `d*f,d*g`, using alignment of
coefficients. A written integral monomial order is represented by an integer.
The selectors determine the applicable instances of these local identities. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

'''
    text += '\n'.join(proof_declaration(key, d, dom) for key, d in items for dom in ('real', 'complex') if dom == 'complex' or
                      not key.endswith(('CircularArcsinhPair', 'ExteriorArctanhPair', 'SimplePoleConjugateRoots')))
    return text + '\nend OSR.RubiExtension.Logarithms\n'


def check_files(args, outputs):
    for path, content in outputs:
        if args.write:
            path.write_text(content)
        elif not path.exists() or path.read_text() != content:
            raise SystemExit(f'{path.relative_to(ROOT)} does not match the Rubi source; rerun with --write')


def mobius_proof(key, d, dom):
    name = key.split('.')[1]
    ty = 'ℝ' if dom == 'real' else 'ℂ'
    a, b = 'mobiusLinear a b x', 'mobiusLinear c d x'
    reciprocal = name.endswith('Reciprocal')
    u = f'{a} / {b}'
    v = f'1 - {b} / {a}' if reciprocal else f'1 - {u}'
    guard = lambda expr: f'0 < {expr}' if dom == 'real' else f'{expr} ∈ Complex.slitPlane'
    ec, fc = ('a - c', 'b - d') if reciprocal else ('c - a', 'd - b')
    if 'Stationary' in name:
        ell = 'Real.log' if dom == 'real' else 'Complex.log'
        local = '1 - (b/d)⁻¹' if reciprocal else '1 - b/d'
        dom_hyp = (f'(hr : 0 < b/d) (hv : 0 < {local})' if dom == 'real' else
                   f'(hr : b/d ≠ 0) (hv : {local} ≠ 0)')
        nnz = "hr.ne'" if dom == 'real' else 'hr'
        hv0 = "hv.ne'" if dom == 'real' else 'hv'
        if reciprocal:
            ne_one = f'fun h => {hv0} (by rw [h, inv_one, sub_self])'
        else:
            ne_one = f'fun h => {hv0} (by rw [h, sub_self])'
        log_nz = ('real_log_nonzero_of_pos' if dom == 'real' else 'complex_log_nonzero_of_ne')
        theorem = 'mobius_stationary_reciprocal' if reciprocal else 'mobius_stationary_direct'
        return f'''theorem {name}_translated_{dom}
    (a b c d e f k x : {ty}) (he : e = {ec}) (hf : f = {fc})
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : {b} ≠ 0)
    {dom_hyp} :
    HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
  subst e f
  have h₁ : b/d ≠ 1 := {ne_one}
  have h := {theorem} {ell} a b c d k x hd hδ hB {nnz} h₁ ({log_nz} hr h₁)
  convert h using 1
  · funext t
    simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf
'''
    return f'''theorem {name}_translated_{dom}
    (a b c d e f k x : {ty}) (he : e = {ec}) (hf : f = {fc})
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : {guard(u)}) (hv : {guard(v)}) :
    HasDerivAt (fun t => {expanded(d['result'], ty, dom, 0, 't')})
      {expanded(d['body'], ty, dom, 0, 'x')} x := by
  subst e f
  have h := {name}_holds_{dom} a b c d k x hδ hu hv
  convert h using 1
  · funext t
    simp [mobiusLinear, mobiusDeterminant, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf
'''


def mobius_files(args, ledger):
    items = list(translate_file(ROOT / 'rubi-extension/3.6.m'))
    rows = {k: row for k, row in ledger.items() if k.startswith('integration.rubiExtension03_06')}
    assert len(items) == len(rows) and {key for key, _ in items} == rows.keys(), 'ledger and source differ'
    section = SECTION.parent / 'Section03_06'
    header = '@[expose] public section\n\nnamespace OSR.RubiExtension.Logarithms\n\n'
    end = '\nend OSR.RubiExtension.Logarithms\n'
    stated = 'module\n\npublic import OSR.Core.Calculus\npublic import OSR.HeadSemantics\n\n' + header + 'open OSR.Calculus\n\n'
    stated += '\n'.join(declaration(key, d, rows[key], i) for i, (key, d) in enumerate(items)) + end
    translated = ('module\n\npublic import OSR.RubiExtension.Chapter03.Section03_06.MobiusStationary\n'
                  'import Mathlib.Tactic.Ring\n\n') + header
    translated += '\n'.join(mobius_proof(key, d, dom) for key, d in items for dom in ('real', 'complex')) + end
    check_files(args, ((section / 'Stated.lean', stated), (section / 'Translated.lean', translated)))
    return len(items)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='regenerate the Lean declarations')
    args = ap.parse_args()
    with (ROOT / 'data/rubi-extension.tsv').open() as f:
        ledger = {r['id']: r for r in csv.DictReader(f, delimiter='\t')}
    rows = {k: row for k, row in ledger.items() if k.startswith('integration.rubiExtension03_04')}
    items = list(translate_file(ROOT / 'rubi-extension/3.4.m'))
    assert len(items) == len(rows) and {key for key, _ in items} == rows.keys(), 'ledger and source differ'
    text = '''module

public import OSR.Core.Calculus
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.PolyLog

@[expose] public section

/-! # Extension rules for aligned logarithms -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus

'''
    text += '\n'.join(declaration(key, d, rows[key], i) for i, (key, d) in enumerate(items))
    text += '\nend OSR.RubiExtension.Logarithms\n'
    check_files(args, ((OUT, text), (SECTION / 'Translated.lean', proofs(items))))
    count = len(items) + mobius_files(args, ledger)
    print(f'{count} extension rule declarations match the Rubi source')


if __name__ == '__main__':
    main()
