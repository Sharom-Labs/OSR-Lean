"""Typed translations of the affine and exponential local result charts."""
from itertools import product

from rubi_extension_conditional import ConditionalForm
from rubi_extension_logarithm_charts import chart_proof_name

NS = 'OSR.RubiExtension.Logarithms.'


def slit(expr):
    return f'Unequal[{expr},0] && Less[Abs[Arg[{expr}]],Pi]'


def on(value, *conditions):
    return f'ConditionalExpression[{value},{" && ".join(conditions)}]'


def let(bindings, body):
    return f'With[{{{bindings}}},{body}]'


def affine_form(rule):
    if rule.path.name != '3.4.m' or rule.name != 'rubiExtension03_04AffineLogAtZeroDirectChart':
        return None
    return ConditionalForm(
        'Int[(a_.+b_.*Log[c_.*(d_+e_.*x_)^p_.])/x_,x]',
        let('d0=d+e*x,z=-e*x/d', let('w0=c*d0^p', on(
            '(a+b*Log[w0]-b*p*Log[1-z])*Log[x]-b*p*PolyLog[2,z]',
            'Unequal[d0,0]', '(Element[p,Integers] || Less[Abs[Arg[d0]],Pi])',
            slit('w0'), slit('x'), slit('1-z')))),
        'FreeQ[{a,b,c,d,e,p},x] && NeQ[d*e,0]',
        {'complex': (chart_proof_name(rule, '_holds_complex'), ': AffineAtZeroConditionalStatement')},
        {NS+k: DEFINITIONS[k] for k in ('AffineAtZeroConditionalStatement', 'affineLog', 'affineLogArg')})


HEADS = {
    'Tan': ('2*I', 'a+b*I', '-(a-b*I)', '-', 'Cos'),
    'Cot': ('2*I', 'a-b*I', 'a+b*I', '', 'Sin'),
    'Tanh': ('2', 'a-b', '-(a+b)', '-', 'Cosh'),
    'Coth': ('2', 'a-b', 'a+b', '', 'Sinh'),
}


def exp_terms(head, mode, left, right, monomial):
    k, constant, numerator, sign, pole = HEADS[head]
    weighted = mode == 'Weight'
    w = f'w=a+b*{head}[c+d*x]'
    prim = 'V=(e+f*x)^(m+1)/(f*(m+1))'
    hypotheses = [f'Unequal[{pole}[c+d*x],0]', slit('w')]
    main = 'V' if weighted else 'x'
    rate = f'({k}*d)'
    correction = '*(e+f*x)^(m+2)/(f^2*(m+1)*(m+2))' if weighted else '*x^2/2'
    z = f'Exp[{k}*c+{k}*d*x]'
    zr = f'Exp[-{k}*c-{k}*d*x]'
    if monomial:
        bindings = f'v={sign}{z if right else zr},{w}'
        if weighted:
            bindings += ','+prim
        value = f'{main}*(Log[w]+Log[1-v])'
        if right:
            value += f'-{rate}{correction}'
        if weighted:
            value += '-Int[(e+f*x)^m*Log[1-v],x]'
        else:
            value += f'{"+" if right else "-"}PolyLog[2,v]/{rate}'
        return let(bindings, on(value, *hypotheses, slit('1-v')))
    bindings = ','.join([f'z={z}'] + ([f'zr={zr}'] if left or right else []) + [w] + ([prim] if weighted else []))
    original = f'({numerator})*z/({constant})'
    u = f'({constant})*zr/({numerator})' if left else original
    v = sign+('zr' if right else 'z')
    hypotheses += [slit('1-u'), slit('1-v')]
    if left:
        hypotheses += [f'Unequal[{original},0]']
    value = f'{main}*(Log[w]-Log[1-u]+Log[1-v])'
    if left != right:
        value += f'{"-" if left else "+"}{rate}{correction}'
    if weighted:
        value += '+Int[(e+f*x)^m*Log[1-u],x]-Int[(e+f*x)^m*Log[1-v],x]'
    else:
        value += f'{"+" if left else "-"}PolyLog[2,u]/{rate}{"-" if right else "+"}PolyLog[2,v]/{rate}'
    return let(bindings, let(f'u={u},v={v}', on(value, *hypotheses)))


def exp_form(rule):
    if rule.path.name != '3.5.m':
        return None
    common = ('expLogFunction', 'expLogPoleFactor', 'expLogScale', 'expLogSign', 'expLogFrequency',
              'expLogExp', 'expLogSource', 'expLogSecond', 'orientedExpLetter', 'expLetterSlopeShift')
    for head, mode, monomial in product(HEADS, ('Base', 'Weight'), (False, True)):
        weighted = mode == 'Weight'
        prefix = f'rubiExtension03_05{head}LogExponential{"Monomial" if monomial else ""}{mode}'
        orientations = ((False, False), (False, True)) if monomial else product((False, True), repeat=2)
        for left, right in orientations:
            direct = not (monomial or left or right)
            left_tag, right_tag = ('R' if b else 'D' for b in (left, right))
            suffix = '' if direct else 'Chart'+('' if monomial else left_tag)+right_tag
            if rule.name != prefix+suffix:
                continue
            lhs = ('(e_.+f_.*x_)^m_.*' if weighted else '')+f'Log[a_+b_.*{head}[c_.+d_.*x_]]'
            _, constant, _, _, _ = HEADS[head]
            params = 'a,b,c,d'+(',e,f' if weighted else '')
            parameter = 'f' if weighted else 'd'
            selectors = f'FreeQ[{{{params}}},x] && '
            if monomial:
                selectors += f'EqQ[{constant},0] && '
            if weighted:
                selectors += 'IGtQ[m,0] && '
            selectors += f'NeQ[{parameter if monomial else f"{parameter}*({constant})"},0]'
            statement = f'ConditionalExp{"Monomial" if monomial else ""}{mode}Statement'
            flags = (right,) if monomial else (left, right)
            sig = ': '+statement+' .'+head.lower()+''.join(' true' if b else ' false' for b in flags)
            proof = '_holds_complex' if monomial else '_result_holds_complex'
            name = NS+rule.name+proof if direct else chart_proof_name(rule, proof)
            statements = {'complex': (name, sig)}
            if direct and head in ('Tanh', 'Coth'):
                statements['real'] = (NS+rule.name+'_result_holds_real', REAL_SIGNATURES[(head, mode)])
            defs = [statement, *common]
            if not monomial:
                defs += ['expLogFirst', 'ComplexExpLetterChartDomain']
            defs += ['expLogWeight', 'expLogWeightPrimitive'] if weighted else ['expLetterRate']
            return ConditionalForm(f'Int[{lhs},x]', exp_terms(head, mode, left, right, monomial), selectors,
                                   statements, {NS+k: DEFINITIONS[k] for k in defs})
    return None


def conditional_form(rule):
    return affine_form(rule) or exp_form(rule)


# Full Lean propositions and the meanings of their helper definitions.
DEFINITIONS = {
    'AffineAtZeroConditionalStatement': ''': Prop :=
  ∀ (a b c d e p x : ℂ), d ≠ 0 → e ≠ 0 →
    PowerExtension.complex.powDefined (d+e*x) p →
    affineLogArg PowerExtension.complex c d e p x ∈ Complex.slitPlane →
    x ∈ Complex.slitPlane → 1-(-e*x/d) ∈ Complex.slitPlane →
    let L := affineLog PowerExtension.complex Complex.log a b c d e p
    let z := fun t => -e*t/d
    HasDerivAt (fun t => (L t-b*p*Complex.log (1-z t))*Complex.log t-
      b*p*Heads.complexPolyLog 2 (z t)) (L x/x) x''',
    'affineLog': '''(P : PowerExtension J) (ℓ : K → K) (a b c d e p t : K) : K :=
  a+b*ℓ (affineLogArg P c d e p t)''',
    'affineLogArg': '''(P : PowerExtension J) (c d e p t : K) : K := c * P.pow (d+e*t) p''',
    'expLogFunction': ''': ExpLogHead → ℂ → ℂ
  | .tan => Complex.tan
  | .cot => Complex.cot
  | .tanh => Complex.tanh
  | .coth => ComplexFunctions.coth''',
    'expLogPoleFactor': ''': ExpLogHead → ℂ → ℂ
  | .tan => Complex.cos
  | .cot => Complex.sin
  | .tanh => Complex.cosh
  | .coth => Complex.sinh''',
    'expLogScale': ''': ExpLogHead → ℂ
  | .tan => -I
  | .cot => I
  | _ => 1''',
    'expLogSign': ''': ExpLogHead → ℂ
  | .cot | .coth => -1
  | _ => 1''',
    'expLogFrequency': ''': ExpLogHead → ℂ
  | .tan | .cot => 2*I
  | _ => 2''',
    'expLogExp': '''(F : ExpLogHead) (c d t : ℂ) : ℂ :=
  exp (expLogFrequency F*c + expLogFrequency F*d*t)''',
    'expLogSource': '''(F : ExpLogHead) (a b c d t : ℂ) : ℂ :=
  a+b*expLogFunction F (c+d*t)''',
    'expLogFirst': '''(F : ExpLogHead) (a b c d t : ℂ) : ℂ :=
  (-(a+b*expLogScale F)/(expLogSign F*(a-b*expLogScale F)))*expLogExp F c d t''',
    'expLogSecond': '''(F : ExpLogHead) (c d t : ℂ) : ℂ :=
  (-(expLogSign F)⁻¹)*expLogExp F c d t''',
    'orientedExpLetter': '''{K : Type} [Inv K] (recip : Bool) (w : K) : K :=
  if recip then w⁻¹ else w''',
    'expLetterSlopeShift': '''{K : Type} [Zero K] (recip : Bool) (k : K) : K :=
  if recip then k else 0''',
    'ComplexExpLetterChartDomain': '''(recip : Bool) (w : ℂ) : Prop :=
  (recip = true → w ≠ 0) ∧ orientedExpLetter recip w ∈ Heads.polyLogPlane''',
    'expLogWeight': '''(e f : ℂ) (m : ℕ) (t : ℂ) : ℂ := (e+f*t)^(m+1)/(f*((m : ℂ)+1))''',
    'expLogWeightPrimitive': '''(e f : ℂ) (m : ℕ) (t : ℂ) : ℂ := expLogWeight e f (m+1) t/(f*((m : ℂ)+1))''',
    'expLetterRate': '''{K : Type} [Neg K] (recip : Bool) (k : K) : K :=
  if recip then -k else k''',
    'ConditionalExpBaseStatement': '''(F : ExpLogHead) (left right : Bool) : Prop :=
  ∀ (a b c d x : ℂ), d ≠ 0 → a-b*expLogScale F ≠ 0 →
  expLogPoleFactor F (c+d*x) ≠ 0 → expLogSource F a b c d x ∈ slitPlane →
  ComplexExpLetterChartDomain left (expLogFirst F a b c d x) →
  orientedExpLetter right (expLogSecond F c d x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*d
  let u := fun t => orientedExpLetter left (expLogFirst F a b c d t)
  let v := fun t => orientedExpLetter right (expLogSecond F c d t)
  let ν := expLetterSlopeShift left k-expLetterSlopeShift right k
  HasDerivAt (fun t => t*(log (expLogSource F a b c d t)-log (1-u t)+log (1-v t))-
    ν*t^2/2-Heads.complexPolyLog 2 (u t)/expLetterRate left k+
    Heads.complexPolyLog 2 (v t)/expLetterRate right k) (log (expLogSource F a b c d x)) x''',
    'ConditionalExpWeightStatement': '''(F : ExpLogHead) (left right : Bool) : Prop :=
  ∀ (a b c d e f x : ℂ) (m : ℕ) (N₁ N₂ : ℂ → ℂ),
  0 < m → f ≠ 0 → a-b*expLogScale F ≠ 0 → expLogPoleFactor F (c+d*x) ≠ 0 →
  expLogSource F a b c d x ∈ slitPlane →
  ComplexExpLetterChartDomain left (expLogFirst F a b c d x) →
  orientedExpLetter right (expLogSecond F c d x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*d
  let u := fun t => orientedExpLetter left (expLogFirst F a b c d t)
  let v := fun t => orientedExpLetter right (expLogSecond F c d t)
  let ν := expLetterSlopeShift left k-expLetterSlopeShift right k
  let L := fun t => log (expLogSource F a b c d t)
  HasDerivAt N₁ ((e+f*x)^m*log (1-u x)) x → HasDerivAt N₂ ((e+f*x)^m*log (1-v x)) x →
  HasDerivAt (fun t => expLogWeight e f m t*(L t-log (1-u t)+log (1-v t))-
    ν*expLogWeightPrimitive e f m t+N₁ t-N₂ t) ((e+f*x)^m*L x) x''',
    'ConditionalExpMonomialBaseStatement': '''(F : ExpLogHead) (right : Bool) : Prop :=
  ∀ (a b c d x : ℂ), d ≠ 0 → a-b*expLogScale F = 0 →
  expLogPoleFactor F (c+d*x) ≠ 0 → expLogSource F a b c d x ∈ slitPlane →
  orientedExpLetter right (expLogSecond F (-c) (-d) x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*(-d)
  let v := fun t => orientedExpLetter right (expLogSecond F (-c) (-d) t)
  HasDerivAt (fun t => t*(log (expLogSource F a b c d t)+log (1-v t))+
    expLetterSlopeShift right k*t^2/2+Heads.complexPolyLog 2 (v t)/expLetterRate right k)
    (log (expLogSource F a b c d x)) x''',
    'ConditionalExpMonomialWeightStatement': '''(F : ExpLogHead) (right : Bool) : Prop :=
  ∀ (a b c d e f x : ℂ) (m : ℕ) (N : ℂ → ℂ),
  0 < m → f ≠ 0 → a-b*expLogScale F = 0 → expLogPoleFactor F (c+d*x) ≠ 0 → expLogSource F a b c d x ∈ slitPlane →
  orientedExpLetter right (expLogSecond F (-c) (-d) x) ∈ Heads.polyLogPlane →
  let k := expLogFrequency F*(-d)
  let v := fun t => orientedExpLetter right (expLogSecond F (-c) (-d) t)
  let L := fun t => log (expLogSource F a b c d t)
  HasDerivAt N ((e+f*x)^m*log (1-v x)) x →
  HasDerivAt (fun t => expLogWeight e f m t*(L t+log (1-v t))+
    expLetterSlopeShift right k*expLogWeightPrimitive e f m t-N t) ((e+f*x)^m*L x) x''',
}

REAL_SIGNATURES = {
    ('Tanh', 'Base'): '''(a b c d x : ℝ) (hd : d ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.cosh (c+d*x) ≠ 0) (_hw : 0 < a+b*Real.tanh (c+d*x))
    (h₁ : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : -Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      Heads.realPolyLog 2 (u t)/(2*d)+Heads.realPolyLog 2 (v t)/(2*d)) (L x) x''',
    ('Tanh', 'Weight'): '''(a b c d e f x : ℝ) (m : ℕ) (N₁ N₂ : ℝ → ℝ) (_hm : 0 < m) (hf : f ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.cosh (c+d*x) ≠ 0) (_hw : 0 < a+b*Real.tanh (c+d*x))
    (h₁ : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : -Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x''',
    ('Coth', 'Base'): '''(a b c d x : ℝ) (hd : d ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.sinh (c+d*x) ≠ 0) (_hw : 0 < a+b*RealFunctions.coth (c+d*x))
    (h₁ : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    let L := fun t => Real.log (a+b*RealFunctions.coth (c+d*t))
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      Heads.realPolyLog 2 (u t)/(2*d)+Heads.realPolyLog 2 (v t)/(2*d)) (L x) x''',
    ('Coth', 'Weight'): '''(a b c d e f x : ℝ) (m : ℕ) (N₁ N₂ : ℝ → ℝ) (_hm : 0 < m) (hf : f ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.sinh (c+d*x) ≠ 0) (_hw : 0 < a+b*RealFunctions.coth (c+d*x))
    (h₁ : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    let L := fun t => Real.log (a+b*RealFunctions.coth (c+d*t))
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x''',
}
