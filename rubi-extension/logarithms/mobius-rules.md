# M: two-term logarithmic quotient

The two terms must be matched together, before generic sum distribution.
Put `A=a+b x`, `B=c+d x`, `δ=b c−a d`, `u=A/B`, and `L=Log[u]`.
The affine factor in the first denominator is matched as `e+f x`, with
both coefficients checked. The second denominator and the result keep
`Log[A/B]` even when the numerator uses `Log[1−B/A]`.

## Worked inputs 51237 and 51238

For 51237 the first denominator is `B (B−A) L`; match `e=c−a`,
`f=d−b`, `k=1`. On the varying domain `u'=δ/B²`, so `L'=δ/(A B)`
and `N'=−δ/[B (B−A)]` for `N=Log[1−u]`. The rule returns
`−N/(δ L)`. The numerator derivative contributes `1/[B (B−A) L]`
and the denominator derivative contributes `N/(A B L²)`, giving both
terms of the original input, with no residual. In 51238 use `e=a−c`,
`f=b−d`, `k=1` and `N=Log[1−B/A]`. Now `N'=δ/[A (A−B)]` and the
same result formula yields `−1/[A (A−B) L]+N/(A B L²)`.

For `δ=0` and `d≠0` the ratio is the constant `r=b/d` wherever the
written denominator is nonzero. Factoring `B^-2` out of the source gives
its constant multiplier `v` as displayed in the stationary rules. The
result `−v/(d B)` has derivative `v/B²` without differentiating either
constant logarithm. For `δ=d=0` at a point with `B≠0` one has `b=0`;
the input is a constant and the released constant rule applies. A pole
at `B=0` is not removed from the source domain by any of these arguments.

`mobius_log_quotient_cover_real` and `mobius_log_quotient_cover_complex`
verify the complete determinant dispatch for each of the two written
shapes. When `δ≠0` the proof uses the varying rule; when `δ=0` and
`d≠0` it uses the stationary rule. When both vanish and the source is
regular, `b=0` and the released constant primitive is used. The complex
coverage statement requires off-cut arguments only in the varying
branch. For example, `A=-2 B` makes `Log[A/B]=Log[-2]` constant, and
`A=B/3` makes the reciprocal numerator `Log[1-B/A]=Log[-2]` constant.
Neither case differentiates `Log` on a cut.

`check_mobius_cube_work.py PATH_TO_WORK_JSON` checks the two written
matches and their absence of residuals, and checks the stationary variants
on proportional-affine specializations. This is not a dispatch replay.

## Conditions and witnesses

- With `A=1+x`, `B=3+2x`, `k=1`, `x=0`, the first varying rule has
  `δ=1`, `u=1/3`. Swap `A,B` for the reciprocal rule. These points work
  over both ℝ and ℂ. For the stationary rules use `A=1+x`, `B=3+3x`
  and their swap. All first denominator factors and both written logs
  are defined on these charts, and `L≠0`.
- Independence is essential: use `k=1+x` in either varying witness.
  The candidate derivative acquires the extra term `−N/(δ L)` at zero.
  In either stationary witness the derivative likewise acquires the
  nonzero primitive for `k=1` (here `k=1+x` is proportional to `B`).
- In each of the four witnesses replace the matched affine factor
  `e+f x` by `e+f x+1/2`, or by `e+(f+1/2)x` and move the evaluation
  point to `x=1/10`. The first summand changes and the candidate result
  does not. This tests the two coefficient conditions independently.
- Dropping `δ≠0` in a varying rule allows its stationary witness, where
  the result divides by zero. Dropping `δ=0` in a stationary rule fails
  on either varying witness: the ratio at zero is not its slope quotient
  (`1/3` versus `1/2`, or `3` versus `2`). For the direct stationary
  rule, for example, `B²` times the source becomes unbounded as `u→1−`
  in that witness, whereas the proposed `v` is constant. The reciprocal
  witness gives the opposite divergence as `u→1+`. Both limits occur
  as `x→−2` from below, with `B` nonzero.
  Dropping `d≠0` in the stationary rules allows the regular constant
  inputs `A=1,B=3`, or their swap, for which `b/d` has no value.
- The varying real rule requires both written log arguments positive.
  For either numerator shape use `A=x−1,B=1,x=0` to violate positivity
  only in `L`; for a violation only in `N` use `A=2+x,B=1,x=0` in
  the direct form and `A=1+x,B=2,x=0` in the reciprocal form. The same
  choices lie on the respective complex cut; the varying log jumps (the
  other log stays off its cut). The stationary logs need defined values
  only, so the complex guards exclude zeros, not negative constants.
  Take `A=0,B=1+x` to make the denominator log argument zero and
  `A=B=1+x` to make the numerator log argument zero and `L=0`.
  Take `A=−(1+x), B=1+x` for a negative real denominator log argument;
  take `A=2(1+x), B=1+x` in the direct form, or their swap in the
  reciprocal form, for a negative real numerator log argument alone.
  Finally `A=1+x,B=3+3x,x=−1` (or the swap) tests the stationary source
  pole independently of the constant log values.
