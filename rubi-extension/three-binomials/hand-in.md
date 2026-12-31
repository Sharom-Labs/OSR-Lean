# Three quadratic binomials — hand-in

This hand-in does not add a dispatch rule beyond the ordered exterior
branch-pole row already prepared. It is a hand-in of the written rules and
local reductions, not a universal coverage theorem for Rubi dispatch.

- **B1/B2:** [First hand-in](first-hand-in.md) gives the original-variable
  pole-raising rule, its necessary guards and measure, and worked case
  12151. The divisor can vanish at a regular source point: constant,
  zero-intercept, or coincident factors have to be collected first.
  `OSR/RubiExtension/Toolkit/CubicHermite.lean` and
  [whole-quadratic.md](whole-quadratic.md) give the squarefree cubic
  reduction with the irreducible quadratic kept whole.
- **B3:** The real terminals use separate ordered and sign-specific
  formulas; see [exterior-charts.md](exterior-charts.md). The ordered
  branch-pole row in §1.1.2.5 is certified over the reals only. The
  written formula for that row need not be on its complex chart even
  when the input is. The separate complex lemmas cover regular split
  cubics and quartics by at most one re-centering; they are not downvalues.
- **B4:** `RationalTerminal.lean`, `RationalIntegral.lean`,
  `ConicIntegral.lean`, and `LowDegreeIntegral.lean` give the rational
  and conic terminals in the Toolkit. The latter now fixes one primitive
  on a neighborhood of a regular point. The origin results collect a
  vanishing integral factor with the monomial before testing its order.
- **B5:** [symbolic-work.md](symbolic-work.md) records the exact symbolic
  partial fractions, the released direct Gauss terminal, and the proved
  reciprocal candidate. The candidate is **not** installed. Matches to
  the released downvalue stay there; a successful pattern match does not
  establish that the returned Gauss argument lies on its proved chart.

[Local coverage](local-coverage.md) records the domain of the complex
coverage lemma and the remaining degeneration gaps. In particular, it does
not enumerate every cancellation at vanishing source bases or prove that
written rules terminate for every parameter configuration. The compatibility
checks compare literal release selectors and insertion anchors; they do not
execute the full released Rubi dispatcher or certify the entire compatibility
set. No new chart or dispatch head is proposed in this hand-in.

## Verification

The shared ledger checker accepted 331 rules, all 11 shared extension
unit tests passed, and the 27 family checks passed. The translator compares
written patterns, guards, results and residuals. The 26 modified or new Lean
modules passed `loial check -j 1 --full`. The hand-in ran the planning mode
of `check-mine`; it did not run a full export or rebuild unchanged importers.

## Kept-aside pass


`held_out_probe.py` made one pass over all 95 integrands, without using
reference antiderivatives. It specialized free constants deterministically,
then compared the complex derivative at an anchor and a nearby point using
55-digit arithmetic (SymPy 1.14.0, mpmath 1.3.0). Phase normalization was
computed from the source and normalized source, not from the primitive's
measured derivative.

| Result | Rows |
|---|---:|
| Elliptic formula derivative agreed | 80 |
| Conic chart differential agreed (rational integral by quadrature) | 5 |
| Unverified: nested radical rejected by polynomial extraction | 8 |
| Unverified: exceeded the per-row 14-second bound | 2 |

The timeouts were 12050 and 12518. No derivative discrepancy was reported.
The five conic results are chart checks, not closed-form terminal checks;
none of these probes verifies a full Rubi dispatch. No rules were adjusted
based on the kept-aside pass.
