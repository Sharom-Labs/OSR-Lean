# Two-angle integrals: Part 1 verification

Source examples: Nasser M. Abbasi's [12000.org collection](https://12000.org/).
The database and stored answers are not shipped here.

## Proof and dispatch

- A0 treats both slopes zero as a constant, including zero orders. A1
  normalizes trig or hyperbolic reciprocal and quotient heads on the
  original source domain and reflects the second angle at the opposite
  slope. The four `.m` rules now perform these steps directly; see
  [literal patterns, proof domains and no-loop argument](normalization.md).
- A2 and A3 test a complementary determinant. The mixed hyperbolic
  zero-determinant case has no real instance, but its possibly imaginary
  multiplier is allowed in the complex coverage proof. A3 is a closed
  `r+s`-term sum, not a tree. A4 removes the other angle by finite
  expansion; when both powers at that angle are nonnegative the proof
  expands them together. Each new pattern has [matching real examples
  and selector witnesses](denominator-witnesses.md).
- A5 first returns a one-angle residual to the release rules (pure sine,
  cosine and reciprocal powers, and the paired-product rules in §§4.7.6
  and 6.7.6). If a terminal rule is not used, the checked recurrence
  decreases the sum of distances of the two orders from `[-1,1]`;
  the nine elementary terminals use polynomial or local logarithmic
  formulas. A reciprocal-sine terminal may itself use a half-angle
  logarithm. This is not a call to the general rational fallback. The
  two rational charts and the pullback from a rational primitive are
  checked separately. There is no half-angle exclusion in coverage.
- Place these patterns in a **fallback phase**: try the unchanged release
  dispatcher on the original input first; only for an unresolved integral
  apply the `.m` extension patterns, and send one-angle residuals back
  to release terminal dispatch. This is stronger than hoping same-symbol
  Mathematica downvalues are tried in their textual insertion order. The
  `.m` snippets are proposed for §§4.7.9 and 6.7.9 in this phase, before
  returning an inert integral. In particular do not install a broad
  normalization rule ahead of positive-power/product-to-sum patterns,
  the first-power multipliers, or the reciprocal-pair patterns.

## Work set

`python3 scripts/check_two_angle_corpus.py /path/to/two-angles/work.json`
(with `mpmath`) reads the two-angle `.m` patterns, selectors and results. The
replay uses named blanks, literal `x_`, repeated bindings, `FreeQ`, and the
defaults of optional `Plus`, `Times` and `Power` patterns. It checks each raw
symbolic input before making two exact parameter substitutions. It does not
execute Wolfram or choose among all of released Rubi's downvalues. The only
extra two-angle step used is the released positive cosine rule (§4.7.9 #56),
read from the release table. For numerical differentiation the one-angle
residuals use the proved A5 primitive evaluator; no two-angle preparation or
fallback is done there.

| Scope | Cases | Result |
|---|---:|---|
| Part 1, equal slopes | 57 | pass |
| Part 1, opposite slopes | 58 | pass |
| Part 2, other slopes | 29 | not attempted |
| Part 3, nonproducts | 18 | not attempted |
| Total | 162 | 115 checked at 690 points |

Each case was differentiated at two real points and one complex point for
each parameter assignment (85 decimal digits, scaled tolerance `1e-45`).
No undefined chains or mismatches, and **0 of 115** used the general
half-angle rational fallback. The largest A3 split in the original proof
chain had **8** residuals. Its largest collected primitive was **74585**,
with **34** terms and **468** lexical tokens in the sampled form, compared
with **1** token in the stored reference. These historical size figures
used specialized coefficients (18 significant digits) and `u` or `v` for
affine angles; they do not compare fully expanded symbolic answers.

## Held-aside set (opened once after the freeze)

The frozen rules at `99c0a9c` were used without tuning on the held-aside
set. Of **68** problems, **54** belong to Part 1 (48 equal and 6 opposite
slopes). All 54 passed at **324** points, without undefined chains or
mismatches. The other 14 have different slopes and were not attempted.
The largest collected primitive was case **74802** (37 terms, 514 sampled
tokens versus 1 reference token). The general rational fallback was not used.

## Compatibility

[`already-solved-precedence.tsv`](already-solved-precedence.tsv) lists
all 772 IDs. Its `yes` means **the existing release path still has
precedence under the stated fallback placement**, not that a matcher or a
stored answer was used as an oracle. The named adjacent release rules are
candidates identified by head/order and slope patterns, not necessarily the
first global match. Rows with `-` claim only the placement argument. This
can be regenerated with `scripts/check_two_angle_corpus.py --precedence`
and the local `already-solved.json`.

A separate numerical sanity check applied the proved chain to the 131
Part 1-shaped compatibility rows: all passed, at 786 points. It says
nothing about which rule Rubi would select. The 641 other compatibility
rows are outside this derivative check (328 different slopes and 313
not Part 1 products); their release paths are unchanged by placement.
