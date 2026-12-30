"""Results of pure functions of a text, kept between runs in .lake/remembered/ (`.lake` is not committed).

A result is found by the SHA-256 of what the function was given and of the scripts that compute it, never by a date
or a file name.  So a text that changes, or a script that changes, is computed again, and nothing has to be cleared.
Deleting the folder is always safe.
"""
from __future__ import annotations

import ast
import atexit
import functools
import hashlib
import os
import pickle
from pathlib import Path

FOLDER = Path(__file__).resolve().parent.parent / ".lake" / "remembered"
SPARE = 3  # a file of results keeps up to this many times what one run used


@functools.lru_cache(maxsize=None)
def digest(text: str) -> bytes:
    return hashlib.sha256(text.encode("utf-8", "surrogatepass")).digest()


def digest_of_files(files) -> bytes:
    h = hashlib.sha256()
    for f in files:
        h.update(digest(str(Path(f).name)) + hashlib.sha256(Path(f).read_bytes()).digest())
    return h.digest()


def scripts_of(start: str) -> list[Path]:
    """This script and all scripts of the project that it imports, also through others: what decides its results."""
    folder = Path(start).resolve().parent
    while folder.name != "scripts":
        folder = folder.parent
    seen, todo = set(), [Path(start).resolve()]
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            names = []
            if isinstance(node, ast.Import):
                names = [(folder, a.name) for a in node.names]
            elif isinstance(node, ast.ImportFrom):
                base = path.parents[node.level - 1] if node.level else folder
                names = [(base, ".".join(filter(None, (node.module, a.name)))) for a in node.names] + [(base, node.module or "")]
            for base, name in names:
                for at in (base, path.parent):
                    whole = at.joinpath(*filter(None, name.split(".")))
                    todo += [p for p in (whole.with_suffix(".py"), whole / "__init__.py") if name and p.is_file()]
    return sorted(seen)


class Memory:
    """The results of one kind of computation.  `scripts`: the files whose code decides the results, or a function that
    lists them."""

    def __init__(self, name: str, scripts) -> None:
        self.path, self.scripts = FOLDER / f"{name}.pickle", scripts
        self.old: dict | None = None
        self.used: dict = {}
        self.new = False

    def load(self) -> dict:
        if self.old is None:
            self.version, self.old = digest_of_files(self.scripts() if callable(self.scripts) else self.scripts), {}
            try:
                stored = pickle.loads(self.path.read_bytes())
                if stored["version"] == self.version:
                    self.old = stored["results"]
            except Exception:  # noqa: BLE001 - whatever is wrong with the file, the results can be computed again
                pass
            atexit.register(self.save)
        return self.old

    def get(self, key: tuple, compute):
        """The result for `key`, which has all that `compute` depends on."""
        old = self.load()
        if key not in self.used:
            if key in old:
                self.used[key] = old[key]
            else:
                self.used[key], self.new = compute(), True
        return self.used[key]

    def save(self) -> None:
        if not self.new:
            return
        rest = {k: v for k, v in self.old.items() if k not in self.used}
        results = {**rest, **self.used} if len(rest) <= SPARE * len(self.used) else self.used
        try:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            part = self.path.with_suffix(f".{os.getpid()}")
            part.write_bytes(pickle.dumps({"version": self.version, "results": results}, protocol=5))
            part.replace(self.path)
        except OSError:
            pass  # the next run computes them again
        self.new = False


def of_text(memory: Memory):
    """Remember a function of one text.  Callers get the same object again and must not change it."""
    def wrap(function):
        @functools.wraps(function)
        def call(text: str):
            return memory.get((function.__name__, digest(text)), lambda: function(text))
        return call
    return wrap
