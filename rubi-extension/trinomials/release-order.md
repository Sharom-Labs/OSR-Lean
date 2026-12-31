# Released rules and extension placement

Rule numbers below refer to the 4.17.3.0 entries in
[`data/rubi-release-rules.tsv`](../../data/rubi-release-rules.tsv).
A fallback must go after the released constructive rules for its shape,
not just after the first rule with the same left-hand side. In particular,
these source-level overlaps are not safe places to insert an extension:

| Extension | Released routes that keep priority |
|---|---|
| Unweighted shared factor | §1.2.2.3 #29, #31 and #54 when their coincidence tests allow progress; the existing radical kernels #33, #37–38 and #42 still own their sign charts. |
| Unweighted factor, conic and zero-intercept charts | §1.2.2.3 #5–10 and #22–27 for integral expansion and first inverse powers, #99–100 for their chosen radical forms, #110–112 for late constructive expansion. |
| Unweighted signed simple pole | §1.2.2.3 #85 for its existing third-kind case, #98 for the lift in binomial order, and #101–109 for the released special coefficients and reciprocal charts. |
| Weighted factor and conic charts | §1.2.2.4 #3–10 for monomials and the square substitution, #15–24 for constructive expansions and normalization, #29–32 and #41–60 for pole reductions and first inverse powers, #103–107 for late division and expansion. |
| Weighted reciprocal, constant-binomial and zero-intercept charts | §1.2.2.4 #3–10, #25–36, and #61–102: keep their monomial, exponent-shift and reciprocal routes when they apply. In particular #101–102 are not inert. |
| Literal constant-binomial cubic fallback | Use only after extracting the constant and after constructive rules for the remaining single quartic radical. It must not take a released solution for the bare quartic. |
| Cubic moment and pole selector | These match normalized residuals, not the original quartic. They follow the shared cubic reduction and keep any released terminal for the normalized input ahead of the extension. |

The terminal `Unintegrable` rules are #113–114 in §1.2.2.3 and
#108–109 in §1.2.2.4. The original-shape fallbacks go immediately before #113 and #108,
respectively, without moving any constructive rule.
`TrinomialReleasePlacement` checks these anchors against the release
table. It also checks a direct overlap: `√(1+2x²)/√(9+3x²+16x⁴)` matches
both released §1.2.2.3 #101 (which hands off to factors) and the signed
simple-pole fallback. The released handoff must get the first attempt;
the existence of a terminal for the fallback does not supersede it. A released rule that produces a different residual
expression is not classified as inert merely because its residual is
not a closed form.

The receiving sections retain §1.1.2.5 #39 (general three-binomial
expansion), §1.1.2.3 #58 and §1.1.2.4 #66 (unweighted and weighted
Appell terminals). In particular the shared-factor and symbolic-order
proofs reuse these terminal expressions; no new Appell head or terminal
is inserted ahead of them. A match to the terminal alone does not show
that an earlier released rule has not already solved the input.

This checks where the additions belong relative to known released
routes. It is not a row-by-row preservation certificate for the baseline
corpus: the baseline records 431 solved inputs in §1.2.2.3 and 881 in
§1.2.2.4, but does not record their rule traces. The statement checker
verifies the written guards and results against Lean, not the assembled
rule priority or the route taken by each baseline input.
