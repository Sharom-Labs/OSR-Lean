"""Read the literal fragment of current CalculusRule declarations, not the historical Rubi formulas.

An unrecognised Lean expression is an explicit coverage gap, never a missing condition.
"""
from __future__ import annotations

import csv
import functools
import json
import re
from pathlib import Path


class Unsupported(Exception):
    """No interpretation for part of the statement or the sample."""


ROOT = Path(__file__).resolve().parents[1]
FIELDS = {"id", "legacyId", "shape", "x", "body", "result", "integrals", "substs", "conditions",
          "excluded", "offCutReal", "offCutComplex", "independent", "point", "priority", "provenance", "description"}
LISTS = {"integrals", "substs", "conditions", "excluded", "offCutReal", "offCutComplex", "independent"}
NEEDED = {"x", "shape", "body", "result"}
ARITY = {".var": 1, ".int": 1, ".const": 1, ".app1": 2, ".app2": 3, ".pow": 2, ".args": 1,
         ".head": 2, ".fn": 2, ".bind": 4, ".pred": 4, ".nil": 0, ".cons": 2, ".eq": 2, ".ne": 2,
         ".gt": 2, ".ge": 2, ".offCutComplex": 1, ".nint": 1, ".rat": 1, ".nrat": 1, ".or": 2, ".defined": 1}
LEX = re.compile(r'"(?:\\.|[^"\\])*"|\s+|--[^\n]*|/-|:=|\+\+|::|[()\[\]{},;⟨⟩]|-?\d+|[.\w\']+|[^\s]')


def tokens(text):
    i = 0
    while i < len(text):
        m = LEX.match(text, i)
        i, token = m.end(), m.group()
        if token == '/-':
            depth = 1
            while depth:
                mark = re.search(r'/-|-/', text[i:])
                if not mark:
                    raise Unsupported('unterminated Lean comment')
                i += mark.end()
                depth += 1 if mark.group() == '/-' else -1
        elif not token.isspace() and not token.startswith('--'):
            yield token


# Reducible aliases from OSR/Toolkit/{ExpressionAbbreviations,Statements}.lean.
ABBREVS = {
    'sumExpression': (2, lambda a, b: ('app2', 'add', a, b)),
    'productExpression': (2, lambda a, b: ('app2', 'mul', a, b)),
    'powerExpression': (2, lambda a, b: ('pow', a, b)),
    'reciprocalExpression': (1, lambda a: ('pow', a, ('int', -1))),
    'rootExpression': (2, lambda a, b: ('app2', 'root', a, b)),
    'squareRootExpression': (1, lambda a: ('app2', 'root', a, ('int', 2))),
    'squareExpression': (1, lambda a: ('pow', a, ('int', 2))),
    'variableExpression': (1, lambda a: ('var', a)),
    'integerExpression': (1, lambda a: ('int', a)),
    'variableX': (0, lambda: ('var', 'x')),
    'xPowerN': (0, lambda: ('pow', ('var', 'x'), ('var', 'n'))),
    'integerNegativeOne': (0, lambda: ('int', -1)),
}
ABBREVS.update({name + 'Expression': (1, lambda a, op=op: ('app1', op, a))
                for name, op in [('exponential', 'exp'), ('logarithm', 'ln'), ('sine', 'sin'), ('cosine', 'cos'),
                                 ('arctangent', 'arctan'), ('hyperbolicArctangent', 'arctanh')]})


class Term:
    def __init__(self, words, reference):
        self.words = [*words, '<end>']
        self.i = 0
        self.reference = reference

    def next(self):
        token = self.words[self.i]
        if token == '<end>':
            raise Unsupported('unexpected end of Lean term')
        self.i += 1
        return token

    def at(self, token):
        if self.words[self.i] == token:
            self.i += 1
            return True
        return False

    def expect(self, token):
        if not self.at(token):
            raise Unsupported(f'expected {token}, read {self.words[self.i]}')

    def parse(self, atom=False):
        token = self.next()
        if token in ('[', '⟨', '('):
            close = {'[': ']', '⟨': '⟩', '(': ')'}[token]
            terms = []
            if not self.at(close):
                terms.append(self.parse())
                while self.at(','):
                    terms.append(self.parse())
                self.expect(close)
            value = terms if token == '[' else terms[0] if token == '(' and len(terms) == 1 else tuple(terms)
        elif token.startswith('"'):
            value = json.loads(token)
        elif re.fullmatch(r'-?\d+', token):
            value = int(token)
        elif token in ARITY and not atom:
            kind = token[1:]
            if kind in ('app1', 'app2', 'const'):
                op = self.next()
                if not op.startswith('.'):
                    raise Unsupported(f'expected constructor for {token}, read {op}')
                value = (kind, op[1:], *(self.parse(True) for _ in range(ARITY[token] - 1)))
            else:
                args = [self.parse(True) for _ in range(ARITY[token])]
                if kind == 'args':
                    value = args[0]
                elif kind == 'nil':
                    value = []
                elif kind == 'cons':
                    value = [args[0], *args[1]]
                elif kind in ('bind', 'head', 'pred'):
                    value = (kind, '#'.join(args[0]), *args[1:])
                else:
                    value = (kind, *args)
                if kind == 'offCutComplex' and self.words[self.i].startswith('"'):
                    value = ('pred', 'osr1#off_cut_complex', self.parse(True), args, [])
        elif (name := token.rsplit('.', 1)[-1]) in ABBREVS:
            arity, make = ABBREVS[name]
            if atom and arity:
                raise Unsupported(f'unparenthesised abbreviation application {token}')
            value = make(*(self.parse(True) for _ in range(arity)))
        elif token.startswith('.') and atom:
            # Lean permits nullary constructors unparenthesised, but not applications.
            value = [] if token == '.nil' else self.constructor(token)
        elif token in ('.antideriv', '.antiderivRec', '.antiderivSubst', '.antiderivShared'):
            value = token[1:]
        else:
            value = self.reference(token)
        if not atom and (self.at('++') or self.at('::')):
            operator = self.words[self.i - 1]
            tail = self.parse()
            if not isinstance(tail, list) or (operator == '++' and not isinstance(value, list)):
                raise Unsupported(f'not a list in {operator}')
            value = [*(value if operator == '++' else [value]), *tail]
        elif not atom and self.at('|'):
            # None of the remaining input can be ignored safely.
            raise Unsupported('Lean term uses |')
        return value

    @staticmethod
    def constructor(token):
        raise Unsupported(f'unsupported bare Lean constructor {token}')


DECL = re.compile(r'(?m)^(?:(?:private|noncomputable|protected) )*def (\w+)\s*:\s*(?:OSR\.Calculus\.)?CalculusRule(?=\s|:=)')
NEXT = re.compile(r'(?m)^(?:/[-*]|@\[|(?:private |noncomputable |protected )*(?:def|theorem|lemma|instance|abbrev)\b|end\b)')


@functools.lru_cache(maxsize=128)
def declarations(path):
    text = path.read_text(encoding='utf-8')
    out = {}
    for m in DECL.finditer(text):
        nxt = NEXT.search(text, m.end())
        out[m[1]] = text[m.end():nxt.start() if nxt else len(text)].strip()
    return out


def tsv(path):
    with path.open(encoding='utf-8', newline='') as f:
        yield from csv.reader((line for line in f if not line.startswith('#')), delimiter='\t')


class Statements:
    def __init__(self, root=ROOT):
        self.root = root
        self.layout = {r[0]: r for r in tsv(root / 'data/layout-v2.tsv') if r[0] != 'id'}
        self.by_name = {r[4].rsplit('.', 1)[-1]: r[0] for r in self.layout.values()}

    def path(self, module):
        return self.root.joinpath(*module.split('.')).with_suffix('.lean')

    def source(self, uid):
        try:
            _, _, stated, proof, name, *_ = self.layout[uid]
        except KeyError:
            raise Unsupported(f'{uid} missing from layout-v2.tsv') from None
        name = name.rsplit('.', 1)[-1]
        start = self.path(stated)
        primary = [start, self.path(proof)]
        for path in dict.fromkeys([*primary, *sorted(start.parent.glob('*.lean'))]):
            if path.is_file() and name in (ds := declarations(path)):
                return path, ds[name]
        raise Unsupported(f'{name} declaration not found in layout modules or their section')

    @functools.lru_cache(maxsize=512)
    def rule(self, uid, stack=()):
        if uid in stack or len(stack) > 20:
            raise Unsupported(f'recursive rule reference: {uid}')
        path, source = self.source(uid)
        words = list(tokens(source))
        if not words:
            raise Unsupported(f'empty declaration in {path.name}')

        def load(name):
            try:
                base_id = self.by_name[name.rsplit('.', 1)[-1]]
            except KeyError:
                raise Unsupported(f'unresolved CalculusRule reference: {name}') from None
            return self.rule(base_id, (*stack, uid))

        if words[0] == 'where':
            data, words = {k: [] for k in LISTS}, words[1:]
        elif words[:2] == [':=', '{'] and words[-1] == '}':
            words = words[2:-1]
            if len(words) > 1 and words[1] == 'with':
                data, words = load(words[0]).copy(), words[2:]
            else:
                data = {k: [] for k in LISTS}
        elif len(words) == 2 and words[0] == ':=':
            return load(words[1])
        else:
            raise Unsupported(f'unsupported CalculusRule declaration in {path.name}')

        def reference(token):
            parts = token.split('.')
            tail = parts.pop() if parts[-1] in ('tail', 'head!') else None
            if len(parts) > 1 and parts[-1] in LISTS | NEEDED:
                field = parts.pop()
                value = load('.'.join(parts))[field]
                return value[1:] if tail == 'tail' else value[0] if tail == 'head!' else value
            raise Unsupported(f'unresolved Lean term: {token}')

        # Only split on a field assignment at the outer level. Nested constructs must be
        # handled by the term parser or rejected; never lose a suffix of a field.
        start = None
        depth = 0
        fields = []
        for i, token in enumerate(words):
            if depth == 0 and i + 1 < len(words) and words[i + 1] == ':=':
                if start is not None:
                    fields.append((words[start], words[start + 2:i]))
                elif i:
                    raise Unsupported(f'unparsed structure prefix: {words[:i]}')
                start = i
            if token in ('(', '[', '⟨', '{'):
                depth += 1
            elif token in (')', ']', '⟩', '}'):
                depth -= 1
        if start is not None:
            fields.append((words[start], words[start + 2:]))
        if not fields or depth:
            raise Unsupported(f'unparsed structure fields in {path.name}')
        for field, term in fields:
            if field not in FIELDS:
                raise Unsupported(f'unrecognised CalculusRule field: {field}')
            while term and term[-1] in (',', ';'):
                term.pop()
            if field in LISTS | NEEDED:
                reader = Term(term, reference)
                data[field] = reader.parse()
                if not reader.at('<end>'):
                    raise Unsupported(f'unparsed suffix of {field}: {reader.words[reader.i:reader.i + 4]}')
            elif field == 'legacyId':
                data[field] = ''.join(term)
        if not NEEDED <= data.keys():
            raise Unsupported(f'missing CalculusRule fields: {sorted(NEEDED - data.keys())}')
        return data
