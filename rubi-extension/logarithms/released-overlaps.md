# Released precedence: literal overlap screen

Run `python3 rubi-extension/logarithms/check_released_overlaps.py PATH_TO_ALREADY_SOLVED_JSON`
on the separate 3,114-entry compatibility corpus. The screen uses the
common `.m` parser and the restricted flat/orderless matcher on the
original inputs and candidate children after linearity, with the same
arithmetic and reciprocal half-power normalization on both sides. It
does not dispatch released rules, model other normalization, or compare
antiderivatives. A row omitted by the screen is not certified disjoint.

All 3,114 inputs parsed. Sum splitting and removal of free factors give
50 candidate descendant bodies, with no additional match or unevaluated
selector. These children overapproximate those passed to `Int` by
`IntSum` and `IntTerm`, which can solve affine powers directly.

Thirteen top-level matches are for
`AffinePowerLogParts`. They must stay with these earlier released routes
in the 4.17.3.0 raw release table. The screen checks the first matching
selector among these three in both that table and the converted table
(respectively rows 6, 7, and 14). Four match rule 9, five match rule 10,
and four match rule 18:

| Inputs | Earlier §3.4 patterns |
|---|---|
| 51838–51840, 51844–51849 | Rule 9 when `(m+1)/2` is an integer and its other selectors hold; rule 10 otherwise. The monomial scale is 1, the log order is 1, and the inner binomial order is 2. |
| 52021–52022, 52026–52027 | Rule 18: affine weight order `3, 2, −2, −3`, respectively; the inner binomial has rational order 2. |

Fourteen more inputs overlap a conditional pole chart. Affine inputs
51343–51346, 51348–51352 and 51354–51355 keep their earlier §3.3
selectors (one rule 3, six rule 4, four rule 6). The quadratic inputs
51843, 52025 and 52066 keep §3.4 rule 17 (converted rule 13). On these
same inputs the older ordered slope or root sign selectors may be
undecidable in the restricted matcher; priority does not depend on
resolving those signs. The screen fails on any unexpected match or
missing precedence entry. Of the 37 release
neighbors named in the compatibility plan, 33 are present; none of those
33 overlaps in this fragment.

Before requiring the literal intercept in `AffineLogAtZero`, the screen
also encountered an unevaluable ratio on five released monomial inputs:
49384, 49691, 49733, 51347 and 51353. Those inputs have no affine
intercept; now the new pattern does not enter its ratio selector there.
This checks the particular identified overlaps, not the full precedence
or before/after result gate. No kept-aside inputs are used.
