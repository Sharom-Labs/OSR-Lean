# Lambert W: work replay before opening the holdout

The 46 work inputs all yield local primitives on the written charts: 32
without the cancelling Jacobian factor and 14 with it. The replay checked
**774 derivatives** at 65 decimal digits with a relative-or-absolute
threshold of `1e-35`. The largest observed scaled discrepancy was below
`1e-59`. No reference primitive was read.

| Check | Points |
|---|---:|
| Written inputs, two signs, real and complex points | 548 |
| Nonreal parameters on the written complex charts | 30 |
| Specializations at order −2 | 52 |
| Specializations at order 0 | 52 |
| Specializations at positive integer order 2 | 52 |
| Specializations at zero rate | 40 |

The real probes include negative `x` when the written exponent domains
permit it. The complex probes approach both sides of the ProductLog cut
and the cut of the chosen coordinate without differentiating across them.
The symbolic cases select a conditional ordinary primitive if the order
isn't decided. Exact specializations at nonpositive integer orders are
then replayed separately, using the logarithmic base or a finite recurrence.
Cases 92586 and 92587 force a resonance even before specialization.

## Released rules considered first

The interpreter is a bounded replay, not a full simulation of Rubi rule
ordering. Its direct elementary routes use release right-hand sides, with
their monomial bindings and nonzero denominators checked. It does not
replace a known elementary route with a PFQ moment:

- For zero rate, use §1.1.1.1 #15/#16. For a nonzero rate and positive
  integer order, use §2.3 #1 and the terminating integer specialization of
  §2.1 #2. Replay at symbolic rate retains the zero-rate alternative rather
  than dividing by an unproved nonzero rate.
- For a cancelled Jacobian, the proved elementary cases in §8.9 #11, #22,
  #30, #33, #35 and #36 are applicable under their respective affine,
  zero-rate or order-one specializations. A log route that writes `Log[w]`
  is not used on the negative real chart; `Log[-w]` comes from the signed
  reduction there. A symbolic order in #35 is not presumed nonzero.
- §8.9 #5–10 includes reductions by parts, reciprocal substitution, and a
  split for the linear argument. Those can leave residual ProductLog
  integrals; they do not generally close these shapes. Reciprocal
  monomials do not require that detour here. §8.9 #29–32 specializes to
  a linear argument; §8.9 #34 and #43 change variables but need another
  step. §8.9 #37–42 uses integer/half-integer relations, order reductions,
  or incomplete gamma. These are not elementary closures on both signed
  charts, and the replay does not count them as such. No general claim of
  priority or failure for the omitted release dispatcher is made.

Run `PYTHONPATH=scripts python3 scripts/check_lambert_w_extension.py` with
`mpmath` and the local summer-2024 corpus. The default run reads no stored
answers and passes only the work partition to the replay.
