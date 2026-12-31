# Lambert W (Rubi §8.9): plan for approval

**Plan only.** No new downvalues, Lean proofs, or heads in this round.
Keep the released constructive routes first wherever their written results
are valid. Put any approved extension in `rubi-extension/8.9.m`, with the
shared ledger and statement check.

## Work set and scope

The summer-2024 Rubi 4.17.3 records for §8.9 contain 65 failures among
420 cases. Reuse the previous family split: hash the **full Rubi command**
with each run of digits replaced by `#` (SHA-256, integer modulo 4), keeping
bucket 0 aside. This gives **46 work and 19 held aside**. Only the work
integrands were materialized and examined; no stored answers or holdout
integrands were used to design the rules. Freeze the implementation and
work replay before evaluating the holdout once.

All 46 work expressions fit two shapes. Here `w = ProductLog[a*x^n]`;
a missing weight, power, or scale takes its ordinary default.

| Shape | Fixed orders | At least one symbolic order | Total |
|---|---:|---:|---:|
| `x^m*(c*w)^p` | 23 | 9 | 32 |
| `x^m*(c*w)^p/(d*(1+w))` | 8 | 6 | 14 |

The first shape needs both parts of the Jacobian, the second cancels
`1+w`. Both occur with reciprocals and symbolic orders; the first also
includes scaled square roots. In the second, `p=0` includes the unweighted
Lambert factor in the denominator, and `n<0` covers monomials written as
reciprocals. This is a **shape count**, not a solve count or a claim about
all parameter values.

## One reduction, three terminal cases

1. **Monomial pullback, with or without a Jacobian factor.** Write
   `δ=0` for the first shape and `δ=1` for the second. Set
   `r=(m+1)/n`, `q=p+r` and choose the signed coordinate `v=τ*w`,
   `τ=±1`, so `v>0` over ℝ or `v` lies on the logarithm slit domain over ℂ.
   Set `R=τ*r`. Retain the original powers in the quotient
   `M=x*x^m*(c*w)^p / (Exp[R*v]*v^q)` rather than distributing fractional
   powers through `a`, `c`, or the monomial. Prove that `M` is locally
   constant by logarithmic differentiation where the written powers
   are differentiable and nonzero. The planned result is
   `M*(J_q(v)+τ*J_(q+1)(v))/n` for `δ=0` and
   `M*J_q(v)/(n*d)` for `δ=1`, where `J_s'(v)=Exp[R*v]*v^(s-1)`.
   The second terminal is **not** evaluated for `δ=1`.
2. **Zero exponential rate (`m=-1`).** Use `J_s(v)=v^s/s` for `s≠0`
   and `J_0(v)=Log[v]`. Neither the formula nor its guard should
   divide by `r`. This subsumes the elementary `dx/x` cases.
3. **Nonzero rate, ordinary order.** For `s∉{0,-1,-2,…}` use
   `v^s/s * HypergeometricPFQ[{s},{1+s},R*v]`. The 1F1 series is entire
   in its argument, so this works without the extra argument cut or
   sign of incomplete gamma. When `s` is a positive integer the same
   moment also has a finite exponential-polynomial primitive; prefer
   available elementary release paths or use a finite recurrence only
   if the work replay warrants it.
4. **Nonzero rate, nonpositive integer order.** Start with
   `J_0(v)=Log[v]+R*v*HypergeometricPFQ[{1,1},{2,2},R*v]`. Then use
   `J_(-k)(v)=(R*J_(1-k)(v)-Exp[R*v]*v^(-k))/k` for positive integer `k`.
   A finite sum or a decreasing recurrence on `k` suffices. This is not
   an optional edge case: two work shapes force `q=-1` or `q=0` even
   though their written orders are symbolic. Dispatch the two moments
   separately. Never infer nonresonance just because the matcher could
   not decide the order; keep the needed parameter condition explicit.

One or two source downvalues should suffice, depending on whether the
matcher can distinguish the absent denominator without a new selector.
The terminal rules consume a single exponential moment, without
`ProductLog`; they cannot return to the source rule. No 65-case table.

## Lean feasibility and domains

- **ProductLog and the chain rule.** [`OSR.Heads.ProductLog`](../../OSR/Heads/ProductLog.lean)
  supplies the principal branch and `hasDerivAt_realProductLog` and
  `hasDerivAt_complexProductLog`. They are built using the vendored
  LeanDLMF inverse construction; Mathlib does not itself supply Lambert
  W. Reuse the derivative and interpretation laws in
  [`Section08_09/Lemmas.lean`](../../OSR/Rubi/Chapter08/Section08_09/Lemmas.lean).
  On the proposed chart assume `a≠0`, `n≠0`, `x≠0`, and `d≠0` when the
  denominator is present. Check the original monomial and all written
  powers. The pullback uses `v'/v=n/(x*(1+w))`; `w≠0` follows from the
  nonzero argument and `w*Exp[w]=a*x^n`. Do not add `x>0` when a real
  integral power already allows negative `x`.
- **Real.** The registered branch requires `a*x^n > -1/e`.
  Choose `τ` to make `v>0`; this permits either sign of nonzero `w`
  without pretending that real fractional powers of a negative base
  exist. Keep the independent domain of `(c*w)^p`, notably for the
  scaled roots. Real `Log[v]` is then available, and the PFQ terminals
  have real arguments and parameters. Existing real `Gamma[s,z]` is
  not a generic real terminal at negative `z` when `s` is not a positive
  integer.
- **Complex.** Use the principal ProductLog off `(-∞,-1/e]`, the written
  powers on their actual derivative domains, and a signed `v` off
  `(-∞,0]`. At nonzero `w`, one of `w` and `-w` is off that last cut;
  prove the two-coordinate coverage separately from the **source** cuts.
  State the local chart conditions in the written result, for example
  using nonzero and `Abs[Arg[...]] < Pi`, not `Re`/`Im` or selectors
  that ask whether a symbolic expression in `x` is on a cut. No claim
  that constants of integration agree between charts.
- **Terminal kernels.** [`HypergeometricPFQ`](../../OSR/Toolkit/HypergeometricPFQ.lean)
  has real and complex `PFQLaws`, including `step` and `exp`. Combine
  those laws with the existing power derivative to give the single
  1F1 moment theorem. The 2F2 derivative is already in
  [`IncompleteGammaSeries.lean`](../../OSR/Toolkit/IncompleteGammaSeries.lean);
  the remaining base identity is `z*1F1(1;2;z)=Exp[z]-1` (by the
  coefficient formula or existing differential laws), followed by
  induction for the negative orders. The registered `HypergeometricPFQ`
  head already accepts 1F1 and 2F2. Existing incomplete-gamma or Ei
  rules can remain ahead on their valid domains; neither is needed for
  joint coverage by the proposed moment terminals.

## Open work after approval

Audit release applicability and the domains on the 46 work inputs,
particularly §8.9 #5–10 and #29–43. These already contain reductions,
monomial substitutions and guarded special cases; the proposal is a
fallback for uncovered forms, not a replacement for that section. Replay
the literal rules with no stored answers and check derivatives on both
real sign charts, on complex regular points, at the moment parameter
resonances, and near (not across) the source and result cuts. Record which
cases close and their conditions before opening the holdout. Any typed
translation for the quotient, PFQ list packing and signed-chart dispatch
belongs in the shared checker with wrong-rule regressions.

Not included in this chart: `x=0` or other removable singularities that
require a separate extension argument, degenerate constant inputs (`a=0`
or `n=0`), zero scales that cannot enter the quotient, the branch point,
values on the ProductLog cut, or indexed/nonprincipal branches. Some of
these are elementary specializations, not counterexamples to the regular
chart. No indexed ProductLog meaning is registered, and none is needed
for the work shapes. Do not add one without approval.
