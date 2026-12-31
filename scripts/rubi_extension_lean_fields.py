"""Read the small, first-order constructor fragment in hand-written rule data.

No elaboration, evaluation of arbitrary Lean code, or simplification of powers
with nonconstant bases. An unrecognized alias or record fails closed.
"""
from fractions import Fraction
import re

from names.lean_source import signature_end

TOKENS = r'"(?:\\.|[^"\\])*"|[\w.]+|\+\+|[^\s]'
CONSTRUCTORS = {
    'Expr.var': ('.var', 1), 'Expr.int': ('.int', 1),
    'Expr.app1': ('.app1', 2), 'Expr.app2': ('.app2', 3),
    'Expr.pow': ('.pow', 2), 'Expr.head': ('.head', 2),
    '.var': ('.var', 1), '.int': ('.int', 1), '.const': ('.const', 1),
    '.app1': ('.app1', 2), '.app2': ('.app2', 3), '.pow': ('.pow', 2),
    '.head': ('.head', 2), '.args': ('.args', 1),
    '.eq': ('.eq', 2), '.ne': ('.ne', 2), '.gt': ('.gt', 2), '.ge': ('.ge', 2),
    '.or': ('.or', 2), '.nint': ('.nint', 1), '.rat': ('.rat', 1), '.nrat': ('.nrat', 1),
    '.defined': ('.defined', 1), '.offCutComplex': ('.offCutComplex', 1),
    '.pred': ('.pred', 4), '.fn': ('.fn', 2), '.bind': ('.bind', 4),
}
ATOMS = frozenset('add sub div mul neg ln exp abs sin cos sinh cosh tan cot tanh coth asin arcsin arccos arcsinh arctanh pi root antideriv antiderivRec antiderivSubst antiderivShared minusOne plusOne negative positive first centered pole arctan sinh cosh'.split())


def snippets(text):
    return re.sub(r'/\-.*?\-/|--[^\n]*', '', text, flags=re.S).strip()


class Reader:
    def __init__(self, index, namespace):
        self.index, self.namespace = index, namespace
        self.active = set()

    def resolve(self, name, namespace):
        candidates = [f'{namespace}.{name}'] if namespace else []
        candidates.append(name)
        while '.' in namespace:
            namespace = namespace.rsplit('.', 1)[0]
            candidates.append(f'{namespace}.{name}')
        return next((n for n in candidates if n in self.index), None)

    def definition(self, name):
        source, decl = self.index[name]
        if decl.kind not in ('def', 'abbrev'):
            raise ValueError(f'{name}: not a rule-data definition')
        ns, _ = source.context(decl.at)
        end = signature_end(source, decl)
        sig = snippets(source.text[decl.at+len(decl.short):end])
        args = []
        while (m := re.match(r'^\(([^:()]+)\s*:\s*(Expr|String|List (?:Condition|Expr|String)|Bool|PoleCase|Kind)(?:\s*:=\s*(\w+|"[^"]+"))?\s*\)', sig)):
            args.extend((name, m[3]) for name in m[1].split())
            sig = sig[m.end():].strip()
        if sig and not re.fullmatch(r':\s*(Expr|Condition|CalculusRule|List Condition|List Expr|List String|List \(String × Expr\)|String|(?:PoleCase|Kind) → (?:Expr|String))', sig):
            raise ValueError(f'{name}: unsupported rule-data binder {sig!r}')
        body = snippets(source.text[end:decl.end])
        opens = tuple((p, names.split()) for p, names in re.findall(r'^open ([\w.]+) \(([^)]*)\)', source.code[:decl.at], re.M))
        return ns, args, body, opens

    def read(self, text, expected=None, namespace=None, locals_=None, opens=()):
        parser = Parser(self, text, namespace if namespace is not None else self.namespace, locals_ or {}, opens)
        value = parser.expr(expected)
        if parser.peek() is not None:
            raise ValueError(f'extra Lean rule-data tokens near {parser.tokens[parser.i:parser.i+6]}')
        return value

    def unfold(self, name, parser, expected):
        if name in self.active:
            raise ValueError(f'cyclic rule-data definition: {name}')
        ns, params, body, opens = self.definition(name)
        simple = re.fullmatch(r':= (Expr\.\w+)(?: (\.[a-z]+))?', body)
        if not params and simple and simple[1] in CONSTRUCTORS:
            constructor, arity = CONSTRUCTORS[simple[1]]
            fixed = (simple[2],) if simple[2] else ()
            return (constructor, *fixed, *(parser.atom() for _ in range(arity-len(fixed))))
        if params or body.startswith('where'):
            # A where-builder's parameters have the constructor types required
            # by their occurrences. Parsing its actual arguments never runs Lean.
            args = {}
            for p, default in params:
                if default is not None and parser.peek() in (None, 'with', ')', '}', ',', ']'):
                    args[p] = self.read(default, namespace=ns, locals_=args, opens=opens)
                else:
                    args[p] = parser.atom()
        else:
            args = {}
        self.active.add(name)
        try:
            if body.startswith('where'):
                chunks = re.split(r'(?:^|\n  |; +)(\w+)\s*:=', body[5:].strip())
                fields = dict(zip(chunks[1::2], chunks[2::2], strict=True))
                recognized = {
                    'id': None, 'shape': None, 'x': None, 'body': None, 'result': None,
                    'integrals': None, 'substs': None, 'independent': None,
                    'conditions': 'conditionList', 'excluded': None,
                    'offCutComplex': None, 'offCutReal': None,
                }
                return {k: self.read(v, recognized[k], ns, args, opens) for k, v in fields.items() if k in recognized}
            if body.startswith('|'):
                arg = parser.atom()
                return self.branch(body, arg, expected, ns, args, opens)
            if not body.startswith(':='):
                raise ValueError(f'{name}: unsupported rule-data body')
            body = body[2:].strip()
            if body.startswith('match '):
                case = re.fullmatch(r'match (\w+) with\s*(.*)', body, re.S)
                if not case or case[1] not in args:
                    raise ValueError('unsupported rule-data match')
                return self.branch(case[2], args[case[1]], expected, ns, args, opens)
            return self.read(body, expected, ns, args, opens)
        finally:
            self.active.remove(name)


    def branch(self, body, arg, expected, ns, args, opens):
        parts = re.split(r'(?:^|\n)\s*\| (\.\w+) =>', body)
        if parts[0].strip():
            raise ValueError('invalid rule-data match')
        cases = dict(zip(parts[1::2], parts[2::2], strict=True))
        if arg not in cases:
            raise ValueError(f'no rule-data match arm for {arg}')
        return self.read(cases[arg], expected, ns, args, opens)


class Parser:
    def __init__(self, reader, text, namespace, env, opens):
        self.reader, self.namespace, self.env, self.opens = reader, namespace, env, opens
        self.tokens, self.i = re.findall(TOKENS, text), 0

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self, want=None):
        got = self.peek()
        if got is None or want is not None and want != got:
            raise ValueError(f'expected {want or "term"}, got {got}')
        self.i += 1
        return got

    def expr(self, expected=None):
        base = self.atom(expected)
        while self.peek() == '++':
            self.take()
            ext = self.atom(expected)
            if not isinstance(base, type(ext)) or not isinstance(base, (tuple, str)):
                raise ValueError('invalid rule-data concatenation')
            if isinstance(base, str):
                if not (base.startswith('"') and ext.startswith('"')):
                    raise ValueError('rule-data concatenation requires string literals')
                base = base[:-1] + ext[1:]
            else:
                base += ext
        if self.peek() == ':':
            self.take(':')
            self.take(':')
            rest = self.expr(expected)
            if not isinstance(rest, tuple):
                raise ValueError('invalid rule-data list tail')
            return (base, *rest)
        return base

    def atom(self, expected=None):
        t = self.take()
        if t == 'let':
            key = self.take()
            self.take(':')
            self.take('=')
            value = self.expr()
            old = self.env
            self.env = old | {key: value}
            try:
                return self.expr(expected)
            finally:
                self.env = old
        if t == 'match':
            subject = self.take()
            self.take('with')
            cases = {}
            while self.peek() == '|':
                self.take('|')
                arm = self.take()
                self.take('=')
                self.take('>')
                cases[arm] = self.expr(expected)
            if subject not in self.env or not cases:
                raise ValueError('invalid inline rule-data match')
            tag = self.env[subject]
            if tag in cases:
                return cases[tag]
            if '_' in cases:
                return cases['_']
            raise ValueError(f'missing inline rule-data arm for {tag}')
        if t == 'if':
            cond = self.take()
            self.take('then')
            yes = self.expr(expected)
            self.take('else')
            no = self.expr(expected)
            if type(self.env.get(cond)) is not bool:
                raise ValueError('rule-data if requires a Boolean parameter')
            return yes if self.env[cond] else no
        if t == '{':
            record = self.expr()
            self.take('with')
            if not isinstance(record, dict):
                raise ValueError('rule-data update requires a record')
            record = record.copy()
            while self.peek() != '}':
                key = self.take()
                self.take(':')
                self.take('=')
                record[key] = self.expr('conditionList' if key == 'conditions' else None)
                if self.peek() == ',':
                    self.take(',')
            self.take('}')
            return record
        if t in ('true', 'false'):
            return t == 'true'
        if t == '(':

            parts = [self.expr(expected)]
            while self.peek() == ',':
                self.take()
                parts.append(self.expr())
            self.take(')')
            return parts[0] if len(parts) == 1 else tuple(parts)
        if t in ('[', '⟨'):
            finish = ']' if t == '[' else '⟩'
            parts = []
            while self.peek() != finish:
                if parts:
                    self.take(',')
                parts.append(self.expr('condition' if expected == 'conditionList' else None))
            self.take(finish)
            return tuple(parts)
        if t == '-':
            n = self.take()
            if not n.isdecimal():
                raise ValueError('expected a negative integer literal')
            return -int(n)
        if t.isdecimal():
            return int(t)
        if t.startswith('"'):
            return t
        if t in self.env:
            return self.env[t]
        # A condition's `.int` and an expression's `.int` share spelling.
        if t in CONSTRUCTORS:
            name, n = CONSTRUCTORS[t]
            types = ('condition', 'condition') if t == '.or' else (None,)*n
            return (name, *(self.atom(kind) for kind in types))
        if t == '.nil':
            return ('.args', ())
        t = {'BinaryOperation.add': '.add', 'BinaryOperation.sub': '.sub',
             'BinaryOperation.mul': '.mul', 'BinaryOperation.div': '.div'}.get(t, t)
        if t.startswith('.') and t[1:] in ATOMS:
            return t
        if (name := self.reader.resolve(t, self.namespace)) is not None:
            return self.reader.unfold(name, self, expected)
        candidates = {self.reader.resolve(f'{ns}.{t}', self.namespace) for ns, names in self.opens if t in names}
        candidates.discard(None)
        if len(candidates) == 1:
            return self.reader.unfold(candidates.pop(), self, expected)
        raise ValueError(f'unknown Lean rule-data token {t!r}')


def canonical(tree):
    """Compare branch-preserving arithmetic, not symbolic identities of powers."""
    if not isinstance(tree, tuple):
        return tree
    if len(tree) == 2 and tree[0] == '.int' and isinstance(tree[1], int):
        return Fraction(tree[1])
    if tree[:2] == ('.app1', '.neg'):
        return canonical(('.app2', '.mul', ('.int', -1), tree[2]))
    if tree[:2] == ('.app2', '.sub'):
        return canonical(('.app2', '.add', tree[2], ('.app1', '.neg', tree[3])))
    if tree[:2] == ('.app2', '.div'):
        return canonical(('.app2', '.mul', tree[2], ('.pow', tree[3], ('.int', -1))))
    body = tuple(canonical(t) for t in tree)
    if body[:1] == ('.pow',) and all(isinstance(t, Fraction) for t in body[1:]):
        a, n = body[1:]
        if a and n.denominator == 1 and abs(n) < 100:
            return a**int(n)
    if body[:1] == ('.app2',) and body[1] in ('.add', '.mul'):
        op = body[:2]
        items = [a for t in body[2:] for a in (t[2:] if isinstance(t, tuple) and t[:2] == op else (t,))]
        identity = Fraction(int(body[1] == '.mul'))
        closed = identity
        terms = []
        for item in items:
            if not isinstance(item, Fraction):
                terms.append(item)
            elif body[1] == '.add':
                closed += item
            else:
                closed *= item
        if closed != identity or not terms:
            terms.append(closed)
        return terms[0] if len(terms) == 1 else (*op, *sorted(terms, key=repr))
    if body[:1] in (('.ne',), ('.eq',), ('.or',)):
        return (body[0], *sorted(body[1:], key=repr))
    return body
