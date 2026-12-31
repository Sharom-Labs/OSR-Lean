#!/usr/bin/env python3
"""Check that each written rule has a unique ledger entry and traceable proofs."""
import csv
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
COLUMNS = 'id rubi_file placement gap lean_real lean_complex measure tests upstream_status'.split()
ID = re.compile(r'^\(\* (integration\.rubiExtension\w+) \*\)$', re.M)
COMMENT = re.compile(r'\(\*.*?\*\)', re.S)
PROOF = re.compile(r'^theorem ([\w.]+)', re.M)


def balanced(text):
    stack = []
    closers = dict(zip(')]}', '([{'))
    for c in text:
        if c in '([{':
            stack.append(c)
        elif c in closers:
            assert stack and stack.pop() == closers[c], text
    assert not stack, text


def main():
    with (ROOT / 'data/rubi-extension.tsv').open() as f:
        ledger = csv.DictReader(f, delimiter='\t')
        assert ledger.fieldnames == COLUMNS
        rows = [r for r in ledger if r['lean_complex'].startswith('OSR.RubiExtension.Exponentials.')]
    wanted = {r['id'] for r in rows}
    assert all(all(row[k] for k in COLUMNS if k != 'lean_real') and row['upstream_status'] == 'not offered' for row in rows)
    proofs = {th for p in (ROOT / 'OSR/RubiExtension').rglob('*.lean') for th in PROOF.findall(p.read_text())}
    seen = []
    for name in dict.fromkeys(row['rubi_file'] for row in rows):
        raw = (ROOT / name).read_text()
        parts = ID.split(raw)
        assert not COMMENT.sub('', parts[0]).strip()
        for id, body in zip(parts[1::2], parts[2::2]):
            if id not in wanted:
                continue
            seen.append((id, name))
            code = COMMENT.sub('', body).strip()
            lhs, rhs = code.split(':=', 1)
            assert lhs.startswith('Int[') and re.search(r', x_Symbol\]\s*$', lhs), id
            assert 'x_' in lhs and not re.search(r'\bx\b', lhs), id
            assert '/;' in rhs and 'FreeQ[' in rhs, id
            assert not re.search(r'\b(?:Re|Im)\[|\bx0\b', rhs), id
            balanced(code)
    assert sorted(seen) == [(r['id'], r['rubi_file']) for r in rows]
    assert len(set(seen)) == len(seen)
    for row in rows:
        for col in ('lean_real', 'lean_complex'):
            for th in row[col].split('; '):
                if th:
                    assert th.rsplit('.', 1)[-1] in proofs, (row['id'], th)
        assert (ROOT / row['tests'].split(';')[0]).is_file(), row['id']
    print(f'{len(seen)} rules: patterns, ledger entries, proof names and test paths checked')


if __name__ == '__main__':
    main()
