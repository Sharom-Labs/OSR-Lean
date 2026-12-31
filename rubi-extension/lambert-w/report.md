# Lambert W extension: verification report

The proposed §8.9 rules reduce both monomial ProductLog shapes to signed
exponential moments. The quotient retains the original powers, so the
reduction does not assume that principal powers distribute over products.
The sign is a local chart condition, not a choice of ProductLog branch.

| Partition | Solved | Not solved in replay | Checked derivatives |
|---|---:|---:|---:|
| Work | 46 / 46 | 0 | 774 |
| Held aside | 18 / 19 | 1 | 312 |

“Solved” means that the written-rule replay returned a primitive on the
specified chart and passed every scheduled derivative check for that input.
This is not a full Rubi execution or an assertion about omitted singular
points. The split hashes the full input command after replacing runs of
digits by `#`; bucket 0 modulo 4 was held aside. The 19 cases were replayed
once at frozen commit `ab5cf85964eede5b384a55ff89b0a0062a4beaf9`. No rule,
parameter probe, or success criterion was changed after that run. Neither
Wolfram Engine nor Mathematica nor the stored reference primitives were used.

## The one held-aside miss

**92632**, `x^m/(d + d*ProductLog[a/x])`, matches the cancelled-Jacobian
chart. Here `n=-1`, `p=0`, and the moment order is `q=-(m+1)`. Since `m` is
symbolic, the ordinary rule returns a conditional `1F1` primitive, correctly
excluding nonpositive integer orders. The fixed generic probe in the frozen
replay uses `m=4`, where `q=-5`; the written condition rejects the probe.
The replay did not redispatch the symbolic result at that probe, so this
input counts as **not solved**. This is neither a derivative mismatch nor a
missing identity: at that specialization the proved recurrence from `J₀`
is the applicable terminal. The recorded score has not been adjusted.

## What is proved and where it applies

- The real theorems use the registered principal ProductLog for arguments
  greater than `-1/e`. The complex theorems use the principal cut domain.
  The two signed coordinates cover nonzero `w` on those source domains;
  the written source powers keep their own domains. In particular, negative
  real `x` is not excluded if the source powers allow it.
- The cancelled shape needs one moment. The other uses two successive
  moments, which are dispatched separately. Zero rate uses the released
  power or log primitive. Positive integer order uses the available
  exponential-polynomial route before `1F1`. Nonpositive integer orders
  use the existing PFQ head for the `2F2` logarithmic base and the proved
  finite recurrence. The generic `1F1` result states nonresonance explicitly.
- The proofs do not give values at the branch point or across the source
  or coordinate cuts. They do not handle indexed branches, degenerate
  zero parameters outside the chart, or removable endpoints without a
  separate argument. No new head was registered.

See the [first verification](first-verification.md), [work replay and
release audit](work-replay.md), and [shared ledger](../../data/rubi-extension.tsv).
Loial checked the Lean proofs; `just check-mine` and the shared ledger and
statement checker passed. The independent numerical derivative checks use
`mpmath` at 65 decimal digits with scaled tolerance `1e-35`; the largest
recorded discrepancies were below `1e-59` in both partitions.
