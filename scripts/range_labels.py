"""The small infix fragment used by written notes and historical cross-check labels.

This matches mathematical condition *names*. It deliberately does not evaluate English
phrases such as 'on the source domain', or equate different root/branch conventions.
"""
import re

from range_statements import Unsupported


WORD = re.compile(r'\s*(?:([A-Za-z_]\w*|π|ℤ|ℚ)|(\d+)|(>=|<=|!=|≠|≥|≤|∈|∉|[()+\-−*/^,;\[\]><=√]))')
OPS = {'+': (30, 'add'), '-': (30, 'sub'), '*': (40, 'mul'), '/': (40, 'div')}
CMP = {'=': 'eq', '!=': 'ne', '≠': 'ne', '>': 'gt', '>=': 'ge', '≥': 'ge',
       '<': 'gt', '<=': 'ge', '≤': 'ge'}
NOT_CLAUSE = (' on ', ' where ', ' near ', ' chart', 'written ', 'positive coordinate')


class Label:
    def __init__(self, text):
        if any(token in text.lower() for token in NOT_CLAUSE):
            raise Unsupported('written label needs its explicit domain or chart')
        self.words = []
        pos = 0
        text = text.strip().replace('−', '-').replace('ℤ', 'Z').replace('ℚ', 'Q')
        while pos < len(text):
            m = WORD.match(text, pos)
            if not m:
                raise Unsupported(f'unreadable formula label: {text[pos:]}')
            tok = next(x for x in m.groups() if x is not None)
            # Distinguish application `k(m)` from juxtaposition `k (m)`.
            self.words.append((tok, m.start() != next(m.start(i) for i in (1, 2, 3) if m[i] is not None)))
            pos = m.end()
        self.words.append(('<end>', False))
        self.i = 0

    def peek(self):
        return self.words[self.i][0]

    def take(self):
        word = self.peek()
        if word == '<end>':
            raise Unsupported('unfinished formula label')
        self.i += 1
        return word

    def accept(self, word):
        if self.peek() == word:
            self.take()
            return True
        return False

    def expect(self, word):
        if not self.accept(word):
            raise Unsupported(f'formula label expected {word}, read {self.peek()}')

    def expr(self, min_precedence=0):
        word = self.take()
        if word == '(':
            a = self.expr()
            self.expect(')')
        elif word == '-':
            rhs = self.expr(49)
            a = ('int', -rhs[1]) if rhs[0] == 'int' and isinstance(rhs[1], int) else ('app2', 'mul', ('int', -1), rhs)
        elif word == '√':
            a = ('app2', 'root', self.expr(49), ('int', 2))
        elif word.isdecimal():
            a = ('int', int(word))
        elif word in ('π', 'Pi'):
            a = ('const', 'pi')
        elif word[0].isalpha():
            opener, spaced = self.words[self.i]
            if opener in ('(', '[') and not spaced:
                self.take()
                close = ')' if opener == '(' else ']'
                args = [self.expr()]
                while self.accept(','):
                    args.append(self.expr())
                self.expect(close)
                a = call(word, args)
            else:
                a = ('var', word)
        else:
            raise Unsupported(f'unreadable formula atom: {word}')
        while True:
            op = self.peek()
            if op == '^':
                if 50 < min_precedence:
                    break
                self.take()
                a = ('pow', a, self.expr(50))
                continue
            if op in OPS:
                k, kind = OPS[op]
                implicit = False
            elif op in ('(', '√') or op != '<end>' and (op.isdecimal() or op[0].isalpha()) and op not in ('in', 'notin', 'or'):
                k, kind = OPS['*']
                implicit = True
            else:
                break
            if k < min_precedence:
                break
            if not implicit:
                self.take()
            a = ('app2', kind, a, self.expr(k + 1))
        return a

    def comparison(self):
        # A parenthesised disjunction and a parenthesised term need different parsers.
        saved = self.i
        if self.accept('('):
            try:
                grouped = self.disjunction()
                self.expect(')')
                return grouped
            except Unsupported:
                self.i = saved
        lhs = self.expr()
        if self.peek() in CMP:
            op = self.take()
            rhs = self.expr()
            return (CMP[op], rhs, lhs) if op in ('<', '<=', '≤') else (CMP[op], lhs, rhs)
        if self.peek() in ('in', 'notin', '∈', '∉'):
            inside = self.take() in ('in', '∈')
            algebra = self.take()
            if algebra not in ('Z', 'Q'):
                raise Unsupported('membership in an unrecognised set')
            return (('' if inside else 'n') + ('int' if algebra == 'Z' else 'rat'), lhs)
        if lhs[0] in ('int', 'nint', 'rat', 'nrat', 'defined', 'offCutComplex', 'pred') and not isinstance(lhs[1], int):
            return lhs
        raise Unsupported('expected comparison or condition predicate')

    def disjunction(self):
        out = self.comparison()
        while self.accept('or'):
            out = ('or', out, self.comparison())
        return out

    def read(self):
        conditions = [self.disjunction()]
        while self.accept(';'):
            conditions.append(self.disjunction())
        self.expect('<end>') if self.peek() != '<end>' else None
        return conditions


def call(name, args):
    if len(args) == 1:
        a, = args
        if name in ('sqrt', 'Sqrt'):
            return ('app2', 'root', a, ('int', 2))
        if name in ('ln', 'Log', 'sin', 'cos', 'abs', 'exp'):
            return ('app1', 'ln' if name == 'Log' else name, a)
        tests = {'defined': 'defined', 'Defined': 'defined', 'DefinedQ': 'defined',
                 'IntegerQ': 'int', 'NonintegerQ': 'nint', 'RationalQ': 'rat', 'OffCut': 'offCutComplex',
                 'OffCutComplex': 'offCutComplex'}
        if name in tests:
            return (tests[name], a)
    preds = {'definednear': 'defined_near', 'opendomain': 'open_domain', 'nonconstant': 'nonconstant',
             'rewrites': 'rewrites', 'above': 'above', 'apart': 'apart'}
    pred = name.lower().removesuffix('q')
    if pred in preds:
        return ('pred', 'osr1#' + preds[pred], 'x', args, [])
    return ('fn', name, args)


def read_infix(text):
    return Label(text).read()
