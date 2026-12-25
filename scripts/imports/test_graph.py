#!/usr/bin/env python3
"""Tests of scripts/imports/graph.py, on small graphs made up here: `python3 scripts/imports/test_graph.py`."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from imports.graph import (ANY, PRIVATE, PUBLIC, PUBLIC_META, UMBRELLA, Graph, Import, Uses, lost, opened, parse,  # noqa: E402
                           passed_on, render, wanted)

PUB, PLAIN = (lambda m, **k: Import(m, True, **k)), (lambda m, **k: Import(m, False, **k))


def uses(*needs, **k) -> Uses:
    return Uses(frozenset(needs), **k)


def graph(**modules) -> Graph:
    return Graph([(m.replace("_", "."), list(i)) for m, i in modules.items()])


class Headers(unittest.TestCase):
    TEXT = "module\n\npublic import OSR.B\nimport OSR.A -- shake: keep (why)\n\n@[expose] public section\n\ntheorem t : True := trivial\n"

    def test_parts(self):
        h = parse(self.TEXT)
        self.assertEqual(h.imports, (PUB("OSR.B"), PLAIN("OSR.A", keep="-- shake: keep (why)")))
        self.assertTrue(h.is_module)
        self.assertTrue(h.after.lstrip().startswith("@[expose]"))

    def test_render_is_stable(self):
        for text in (self.TEXT, "theorem t : True := trivial\n", "/- A comment. -/\n\n@[expose] public section\n",
                     "module\n\n/-! Title -/\n", "/-\nCopyright\n-/\nmodule\n\nimport OSR.A\n/-! Title -/\n",
                     "module -- shake: keep-downstream\nimport OSR.A\n-- a word on B\nimport OSR.B\n\nopen OSR\n"):
            once = render(parse(text), [PLAIN("OSR.C"), PUB("OSR.B")])
            self.assertEqual(once, render(parse(once), [PLAIN("OSR.C"), PUB("OSR.B")]))
            self.assertEqual(list(parse(once).imports), [PUB("OSR.B"), PLAIN("OSR.C")])
            self.assertTrue(parse(once).is_module)
            for line in text.splitlines():  # nothing but imports gets lost
                self.assertTrue(not line.strip() or "import " in line or line in once, line)

    def test_modifiers(self):
        for line in ("import A", "public import A", "meta import A", "public meta import A", "import all A"):
            self.assertEqual(str(parse(f"module\n{line}\n").imports[0]), line)

    def test_several_on_one_line_and_text_that_looks_like_an_import(self):
        h = parse("module\nimport A\n\n/-! import B -/\nimport_tactic\n")
        self.assertEqual(h.imports, (PLAIN("A"),))


class Choice(unittest.TestCase):
    def setUp(self):
        # Top sees Low through Mid; Side imports Low for its proofs only
        self.g = graph(OSR_Low=[], OSR_Mid=[PUB("OSR.Low")], OSR_Side=[PLAIN("OSR.Low")], OSR_Other=[], OSR_Top=[PUB("OSR.Mid")])

    def pick(self, u: Uses, old=(), providers=None):
        return wanted(self.g, "OSR.New", u, list(old), providers or {})

    def test_implied_and_unused(self):
        got = self.pick(uses(("OSR.Low", PUBLIC), ("OSR.Mid", PUBLIC)), [PUB("OSR.Low"), PUB("OSR.Mid"), PUB("OSR.Other")])
        self.assertEqual(got, [PUB("OSR.Mid")])

    def test_public_only_if_needed(self):
        self.assertEqual(self.pick(uses(("OSR.Low", PUBLIC), ("OSR.Mid", PRIVATE))), [PUB("OSR.Low"), PLAIN("OSR.Mid")])

    def test_plain_imports_are_not_passed_on(self):
        got = self.pick(uses(("OSR.Low", PRIVATE), ("OSR.Side", PRIVATE)))
        self.assertEqual(got, [PLAIN("OSR.Low"), PLAIN("OSR.Side")])

    def test_a_name_in_the_text(self):
        self.assertEqual(self.pick(uses(("OSR.Low", ANY))), [PLAIN("OSR.Low")])
        self.assertEqual(self.pick(uses(("OSR.Low", ANY), ("OSR.Mid", PUBLIC))), [PUB("OSR.Mid")])

    def test_meta(self):
        self.assertEqual(self.pick(uses(("OSR.Low", PUBLIC_META))), [PUB("OSR.Low", meta=True)])

    def test_keep(self):
        old = [PLAIN("OSR.Other", keep="-- shake: keep")]
        self.assertEqual(self.pick(uses(("OSR.Low", PUBLIC)), old), [PUB("OSR.Low"), *old])

    def test_attributes(self):
        u = uses(("OSR.Low", PUBLIC), indirect=frozenset({"OSR.Other", "Mathlib.X"}))
        self.assertEqual(self.pick(u), [PUB("OSR.Low")])
        self.assertEqual(self.pick(u, [PUB("OSR.Other")]), [PUB("OSR.Low"), PLAIN("OSR.Other")])

    def test_open_namespace(self):
        u = uses(("OSR.Low", PUBLIC), namespaces=(("OSR.N", "N"),))
        self.assertEqual(self.pick(u, providers={"OSR.N": {"OSR.Top", "OSR.Other"}}), [PUB("OSR.Low"), PLAIN("OSR.Other")])
        self.assertEqual(self.pick(u, providers={"OSR.N": {"OSR.Low"}}), [PUB("OSR.Low")])
        self.assertEqual(self.pick(u), [PUB("OSR.Low")])

    def test_shared_files_do_not_open_rules(self):
        stated = "OSR.Rubi.Chapter01.Section01_01_01_01.StatedRule033"
        g = Graph([(stated, []), ("OSR.Low", []), ("OSR.Big", [PUB("OSR.Low")])])
        u = uses(namespaces=(("OSR.N",),))
        self.assertEqual(wanted(g, "OSR.Toolkit.X", u, [], {"OSR.N": {stated, "OSR.Big"}}), [PLAIN("OSR.Big")])

    def test_many_mathlib_modules(self):
        names = [f"Mathlib.M{n}" for n in range(8)]
        g = Graph([*((m, []) for m in names), (UMBRELLA, [PUB(m) for m in names[:7]])])
        needs = [(m, PRIVATE) for m in names]
        self.assertEqual(wanted(g, "OSR.New", uses(*needs), [], {}), [PLAIN("Mathlib.M7"), PLAIN(UMBRELLA)])
        self.assertEqual(len(wanted(g, "OSR.New", uses(*needs[:4]), [], {})), 4)
        self.assertEqual(wanted(g, "OSR.New", uses(*needs[1:], ("Mathlib.M0", PUBLIC)), [], {}),
                         [PUB("Mathlib.M0"), PLAIN("Mathlib.M7"), PLAIN(UMBRELLA)])

    def test_stable(self):
        u = uses(("OSR.Low", PUBLIC), ("OSR.Side", PRIVATE), indirect=frozenset({"OSR.Other"}))
        once = self.pick(u, [PUB("OSR.Other"), PUB("OSR.Top")])
        self.assertEqual(once, self.pick(u, once))


    def test_init_needs_no_import(self):
        g = graph(Init_Core=[], OSR_New=[])
        u = uses(("Init.Core", PRIVATE), namespaces=(("Nat",),))
        self.assertEqual(wanted(g, "OSR.New", u, [], {"Nat": {"Init.Core"}}), [])
        self.assertEqual(render(parse("theorem t : True := trivial\n"), []), "module\n\ntheorem t : True := trivial\n")


class Others(unittest.TestCase):
    """A header of a shared file must not break the files that rely on it."""

    def setUp(self):
        self.old = [PUB("OSR.A"), PUB("OSR.B")]
        self.g = graph(OSR_A=[], OSR_B=[], OSR_Shared=self.old, OSR_Mid=[PUB("OSR.Shared")], OSR_User=[PUB("OSR.Mid")])
        self.uses = {"OSR.User": uses(("OSR.B", PRIVATE), ("OSR.Shared", PUBLIC)), "OSR.Mid": uses()}

    def test_lost(self):
        self.assertEqual(lost(self.g, "OSR.Shared", self.old, [], self.uses, {}), {"OSR.B": {"OSR.User"}})
        self.assertEqual(lost(self.g, "OSR.Shared", self.old, [PLAIN("OSR.B")], self.uses, {}), {"OSR.B": {"OSR.User"}})
        self.assertEqual(lost(self.g, "OSR.Shared", self.old, [PUB("OSR.B")], self.uses, {}), {})

    def test_passed_on(self):
        kept, relying = passed_on(self.g, "OSR.Shared", self.old, [PLAIN("OSR.B")], self.uses, {})
        self.assertEqual((kept, relying), ([PUB("OSR.B")], {"OSR.User"}))
        self.assertEqual(passed_on(self.g, "OSR.Shared", kept, [PLAIN("OSR.B")], self.uses, {})[0], kept)

    def test_the_graph_stays_as_it_was(self):
        before = list(self.g.reach)
        lost(self.g, "OSR.Shared", self.old, [], self.uses, {})
        self.assertEqual(before, self.g.reach)


class Opens(unittest.TestCase):
    def test_forms(self):
        text = "open OSR.A B hiding x\nopen scoped C in\nopen D (y z)\n-- open E\n/- open F -/\nnamespace OSR.T\nopen OSR.T\n"
        plain = {min(names, key=len) for names in opened(text)}
        self.assertEqual(plain, {"OSR.A", "B", "C", "D"})

    def test_relative(self):
        self.assertIn("OSR.T.K", next(n for n in opened("namespace OSR.T\nopen K\n")))


if __name__ == "__main__":
    unittest.main()
