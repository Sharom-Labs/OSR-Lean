# Signed weighted handoff

`SignedWeight.lean` proves the transfer to the conic and reciprocal cubic
with the original square roots, in either field interpretation. The
divided cubic differential is used only off the stationary point. The
separate signed-parameter theorem works at a regular original center as
well. These are transfer theorems: each still needs a terminal primitive
on the specified local chart.

`scripts/check_quartic_quotient_witnesses.py` reads only the named work
inputs and compares derivatives of specialized terminal expressions to
the written integrands. Run it with SymPy and mpmath on the Python path.

| Work ID | Witness | Derivative probes |
|---|---|---:|
| 39361 | Signed conic, exact partial fractions | 5 |
| 39596 | Split cubic with nonzero ordinary residue | 5 |
| 39604 | Centered Appell, split factors in both domains and irreducible factor over ℂ | 6 |
| 39460 | Exact zero ordinary residue after transport | 5 |
| 39725 | Seven branch-pole corrections | 4 |

The probes include negative and positive real points, complex points on
both sides of the real axis, and the regular center for the first four
rows. The branch-pole example excludes the original pole. These are
specialized witnesses, not coverage counts for general source parameters.

The `--work-probes` run checks 146 sources (438 probes) at split or
centered specializations. It does not establish general parameter or
written-rule coverage. The `--released-shape-candidates` run finds 24
literal grade-A candidates: 39347–39354 and 39479–39494. In every one,
`t D(t) T(t)` has a repeated factor, so none is eligible for the
squarefree elliptic path. Their released degeneracy handling stays first;
the candidate scan is not a substitute for the final dispatch audit.
