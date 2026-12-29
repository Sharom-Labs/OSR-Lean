#!/usr/bin/env python3
"""Small behavior examples for the historical layout migration."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from apply import Transformer
from layout_apply import context, cycles, placement, references, render, source, transform


class LayoutTests(unittest.TestCase):
    def test_closed_namespace_does_not_leak_its_open(self):
        src = source.Source("OSR.Old", Path("Old.lean"), [
            "namespace Demo", "open Nat", "end Demo", "open Int", "def y := 1",
        ])
        self.assertEqual(source.context_at(src, 4), ["open Int"])

    def test_import_cycle_does_not_include_its_user(self):
        graph = {"a": {"b"}, "b": {"a"}, "c": {"a"}}
        self.assertEqual([set(c) for c in cycles.cycles(graph)], [{"a", "b"}])

    def test_helper_used_by_sibling_sections_goes_to_parent(self):
        modules = {"OSR.Rubi.C1.S01_02_03.Proofs", "OSR.Rubi.C1.S01_02_04.Proofs"}
        self.assertEqual(placement.lca_lemmas(modules), "OSR.Rubi.C1.S01_02.Lemmas")

    def test_overlapping_reference_edit_keeps_the_outer_replacement(self):
        self.assertEqual(references.edit("foo.bar + y", [(10, 17, "new"), (14, 17, "baz")], 10), "new + y")

    def test_module_graph_reads_public_and_meta_imports(self):
        modules = {"OSR.Test": "module\npublic import OSR.Library\nmeta import Lean\n"}
        self.assertEqual(render.ModuleOutput().module_graph(modules), {"OSR.Test": {"OSR.Library", "Lean"}})

    def test_gone_open_is_removed(self):
        mover = context.DeclarationContext()
        mover.all_namespaces = {"Old", "Live"}
        self.assertEqual(mover.fix_open("open Old Live", {"Old"}, ""), "open Live")

    def test_empty_layout_does_not_invent_modules(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "data").mkdir()
            for name in ("rename-v2", "layout-v2"):
                (root / "data" / f"{name}.tsv").write_text("# fixture\n", encoding="utf-8")
            with patch.object(transform, "ROOT", root), patch.object(placement, "ROOT", root):
                self.assertEqual(Transformer(root / "ilean").run(), {})


if __name__ == "__main__":
    unittest.main()
