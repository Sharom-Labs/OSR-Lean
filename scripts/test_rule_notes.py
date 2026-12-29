import hashlib
from pathlib import Path
import tempfile
import unittest

import rule_notes


class RuleNotesTests(unittest.TestCase):
    def test_same_shared_text_gets_the_same_key_on_separate_branches(self):
        shared = "a shared finding"
        key = "=" + hashlib.sha256(shared.encode()).hexdigest()[:10]
        a = rule_notes.render({"a": [shared], "b": [shared]}, {"legacy": "=19"})
        b = rule_notes.render({"c": [shared], "d": [shared]})
        self.assertIn(f"{key}\t{shared}\n", a)
        self.assertIn(f"{key}\t{shared}\n", b)
        self.assertIn("=19\tlegacy\n", a)

    def test_collision_extends_the_content_key_without_reassigning_the_old_one(self):
        text = "shared finding"
        digest = hashlib.sha256(text.encode()).hexdigest()
        prior = "=" + digest[:10]
        extended = "=" + digest[:11]
        rendered = rule_notes.render({"a": [text], "b": [text]}, {"existing text": prior})
        self.assertIn(f"{prior}\texisting text\n", rendered)
        self.assertIn(f"a\t{extended}\n", rendered)
        self.assertEqual(rule_notes.merge_keys({"existing text": prior}, {text: prior}),
                         {"existing text": prior, text: extended})

    def test_rule_order_and_note_order_survive_later_definitions(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "notes.tsv"
            path.write_text("r\t=later\tlocal\t=17\ns\t=17\n=17\told\n=later\tnew\n", encoding="utf-8")
            self.assertEqual(list(rule_notes.read(path).items()),
                             [("r", ["new", "local", "old"]), ("s", ["old"])])
            with path.open("a", encoding="utf-8") as stream:
                stream.write("=17\tdifferent text\n")
            with self.assertRaisesRegex(ValueError, "=17 defines two different notes"):
                rule_notes.read(path)
