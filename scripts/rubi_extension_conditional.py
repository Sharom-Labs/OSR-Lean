"""Typed statement input for a result with a written local condition.

The family specifies the translation of the condition and the value into a
Lean proposition. The shared checker checks the entire result (including
lexical bindings), selectors, all named proposition helpers, and domains.
"""
from dataclasses import dataclass

from rubi_restated import term


def has_conditional(tree):
    return isinstance(tree, list) and (tree[0] == 'ConditionalExpression' or
                                       any(map(has_conditional, tree[1:])))


def result_parts(tree):
    bindings = []
    while isinstance(tree, list) and len(tree) == 3 and tree[0] == 'With':
        bindings.append(tree[1])
        tree = tree[2]
    if not isinstance(tree, list) or len(tree) != 3 or tree[0] != 'ConditionalExpression':
        raise ValueError('expected ConditionalExpression under zero or more With bindings')
    if any(map(has_conditional, (*bindings, *tree[1:]))):
        raise ValueError('unsupported nested ConditionalExpression')
    return bindings, tree[1], tree[2]


@dataclass(frozen=True)
class ConditionalForm:
    pattern: str
    result: str
    selectors: str
    statements: dict[str, tuple[str, str]]  # domain → (qualified theorem, signature)
    definitions: dict[str, str]  # qualified helper → explicit Lean declaration tail

    def check_written(self, rule):
        for label, actual, expected in (
            ('pattern', rule.pattern, term(self.pattern)),
            ('selectors', rule.guards, term(self.selectors)),
            *zip(('local bindings', 'value', 'condition'), result_parts(rule.result),
                 result_parts(term(self.result)), strict=True),
        ):
            if actual != expected:
                raise ValueError(f'{rule.id}: written conditional {label} differs')
