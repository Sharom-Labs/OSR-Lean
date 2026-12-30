# Two-angle Rubi extension

- [Part 1](two-angle-verification.md): equal and opposite slopes, over ℝ and ℂ.
- [Part 2 proposal](plan-2.md) and [release audit](harmonics.md): different
  slopes, finite harmonics over ℂ. The work cases close on the audited
  charts. The complementary chart and resonance fallback await an ownership
  decision; the one-time Part 2 held-aside run is still pending.

## Wolfram Engine

This worktree has no `check_rubi.wl` harness or Wolfram Engine run results
for the two-angle extension. None of the reported checks used Wolfram: the
proofs are checked in Lean, and the literal downvalue replay and derivative
checks run in Python. The replay is not evidence of Wolfram's actual
selection order. Leave the separate exponentials lane's harness and results
in place. Ask before any Wolfram or Mathematica run for this extension.
