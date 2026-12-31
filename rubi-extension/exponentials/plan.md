# Exponentials times angle powers — plan for review

The section numbers on the work IDs are collection labels, not Rubi rule numbers. The release comparison below uses Rubi 4.17.3.0 as recorded in `data/rubi-release-rules.tsv`. The rule comparison and execution results are recorded separately below. The formulas do not use the stored answers.

## 1. The 79 work problems

Write `u=d+e x`, `W=F^(c(a+b x))` (or an explicitly written exponential), and `S,C=sin,cos` or `sinh,cosh`. Use the following exponent vectors for the six angle heads, in order: `S:(1,0)`, `C:(0,1)`, `S/C:(1,−1)`, `C/S:(−1,1)`, `1/C:(0,−1)`, `1/S:(−1,0)`. Add their vectors weighted by their orders. The resulting orders of `S,C` are `P,Q`. This counts shapes, not the branches of symbolic parameters. In particular, a symbolic pair can specialize to a cancellation, a single power, or two equal powers.

| Shape after normalization | Trig IDs | Hyperbolic IDs | Count |
|---|---|---|---:|
| One quotient at symbolic order | 73020, 73021, 73037 | 86367 | 4 |
| Root pair cancels: `P=Q=0` | 73212, 73218 | 86549, 86552, 86555 | 5 |
| Root pair leaves one power | 73225, 73228, 73231 | 86562, 86563, 86565, 86568 | 7 |
| Root pair leaves two equal powers | 73220 | 86557, 86560 | 3 |
| Root pair leaves two unequal, nonzero powers | 73221, 73222, 73227, 73229, 73230 | 86558, 86559, 86561, 86564, 86566, 86567 | 11 |
| Two symbolic powers, identical or reciprocal heads | 73233, 73236, 73238–73240 | 86573, 86575–86577 | 9 |
| Two symbolic powers, independent exponent vectors | 73241, 73242, 73244–73246, 73249, 73250, 73252 | 86578–86582, 86584–86588 | 18 |
| Linear combination `W (g C+f S)^n` | 73264–73266, 73272, 73273, 73281, 73283–73287 | 86614–86624 | 22 |
| **Total** | **38** | **41** | **79** |

## 2. What Rubi does already

- **Quotients.** §4.7.7 #11–12 and §6.7.7 #11–12 expand integer tan/cot or tanh/coth powers; `IntegerQ[n]` is not established for the four symbolic inputs. An inert normalization such as §4.7.1 #7–8, §4.7.2 #3–4, or §4.7.3 #9–10 has a `Known…IntegrandQ` selection on the remaining factor. Even if selected, it only leaves `Int[W S^n C^(−n),x]` (swapped for cot/coth), or the corresponding ratio of scaled reciprocal powers. There is no symbolic two-power terminal in the exponential section.
- **Products.** §4.7.3 #1–2 and §4.7.2 #1 show the reciprocal cancellation, with the appropriate `KnownSecantIntegrandQ` or `KnownTangentIntegrandQ`; §4.7.1 #1–4 and §4.7.3 #3–6 show the mixed quotient/reciprocal rewrites. These are normalization rules, not direct matches guaranteed for `W`. Compare the residuals after dropping the locally constant factors: `Int[W,x]` when the orders cancel, `Int[W S^P,x]` or `Int[W C^Q,x]` for a single power, and `Int[W S^P C^Q,x]` otherwise. For example, 73212 is already elementary once cancellation is recognized; 73228 leaves `W S^(1/2)`; 73227 leaves `W S^(−1) C^(1/2)`; 86560 leaves `W S^(−1/2) C^(−1/2)`. In both exponential sections #9–10 rewrite a noninteger pure sine/cosine power to `Int[W exp(−m κ u) (exp(2κ u)∓1)^m,x]` with the compensating factor. §2.3 #58–59 and #67–68 already give single exponential-binomial routes (integer/positive-constant selection, or a locally constant ratio), if the syntax matches and their written parameters and arguments are defined. The single-power gap is therefore principally *reachability*, not a missing special function. The generic two-power residual has no such terminal: §4.7.7 #45–47/#50 and §6.7.7 #43–45/#48 require positive integer orders. Equal powers can combine by doubling the exponential coordinate; these release rules do not supply that noninteger route. In the hyperbolic case use the analogous form, not the numbered inert trig rules: there are no §6.7.1–3 rows in this release table.
- **Linear combinations.** §4.7.7 #38 and §6.7.7 #36 canonicalize affine arguments of a single trig/hyperbolic head, not an `Add` of two heads. The balanced affine-in-one-head rules (§4.7.7 #27–37, §6.7.7 #25–35) have different patterns, e.g. a constant plus one head with coefficient tests `f=±g`. The positive-integer sum cases have an expansion route; the general negative or fractional power is not expanded finitely, and an unspecified `n` cannot use `IGtQ`. Converting the sum to two exponential modes exposes the §2.3 binomial residual; a bare complex constant coefficient cannot be passed to `GtQ`, and the original #58/#67/#68 formulas must not be used at zero rate, a singular parameter, or on a forbidden argument cut. The special-slope work rows are handled by switching modes, not by adding separate rules for their slopes.

Run the extension **after** the existing elementary, integer expansion, recurrence, and defined closed-form routes. Put the product fallback at the tail of §4.7.7/§6.7.7 (before terminal failure, after #50/#48 respectively); put the two-mode sum there too, using the same terminal as the product. At the implementation stage rerun the 558 `already-solved` cases with the extension disabled and enabled; require the original successful route to win. In particular retain integer quotients (e.g. 73005), the integer product expansion (73125, 86412), pure reciprocal ₂F₁ cases (73054), and sum expansion or elementary resonance cases (73253, 86594). Ordering must not let a generic fallback intercept an intermediate of a successful old route. No held-back inputs are needed for planning.

## 3. Written rules and domains

Write `u=d+e*x`, `W=F^ex`, where `ex` is affine and has slope `b*c` in
`c*(a+b*x)`. Write `λ=Coeff[ex,x,1]*Log[F]` and let `κ=I` for the circular
case and `κ=1` for the hyperbolic case. Over ℝ the weight formula uses
`F>0`; over ℂ the base is constant, so `F!=0` suffices. The derivative
never differentiates this fixed logarithm with respect to `F`.

- **E0 — released elementary rules.** Constant angles and weights,
  integer expansions, and one surviving exponential mode stay with
  released rules where they already complete. Two orders that cancel
  leave the exact written angles outside `Int[W,x]`. If the selected
  mode has normalized order parameter `β=1`, the sum rules use the
  written elementary result instead of a special function.
- **E1 — normalization.** Multiply each head's sine/cosine exponent
  vector by its written order and add the vectors. Keep the source
  powers intact in the quotient of the source angle factor by the
  residual angle factor. The logarithmic derivative of this quotient
  is zero. Write the new sine/cosine powers in `Int[...,x]`; a zero
  order drops out. Preserve written reciprocal poles. A factor of
  order one may be split into its two exponential modes, leaving one
  power in each residual. See `released-continuations.md` for 73212
  and 73228.
- **E2 — one binomial.** Factor `L=A Exp[σ κ u]+B Exp[-σ κ u]`, with
  `σ=1` or `-1`, and write `z=-(B/A) Exp[-2 σ κ u]`. If `Y` denotes
  `W Exp[n σ κ u]`, then `Y'=βρY` and `z'=ρz` with `ρ=-2 σ κ e` and
  `β=(λ+n σ κ e)/ρ`. Multiply the Gauss primitive of the normalized
  density by the written quotient `L^n/(Exp[n σ κ u](1-z)^n)`. The
  elementary case `β=1` uses `(1-z)^(n+1)` with its compensating
  factor. Equal sine and cosine orders use the same identity at the
  doubled angle, with **both** written source powers in the quotient.
  Pure single-power inputs with a released continuation do not need
  an extension terminal.
- **E3 — two unequal orders.** At `z=Exp[-2 σ κ u]` the two normalized
  factors are `(1-z)^p` and `(1+z)^q`. Put
  `β=(λ+(p+q) σ κ e)/ρ`. The normalized primitive is
  `W Exp[(p+q) σ κ u] AppellF1[β,-p,-q,1+β,z,-z]/(βρ)`.
  Its multiplier is the quotient of the original angle powers by
  `Exp[(p+q) σ κ u](1-z)^p(1+z)^q`. The explicitly written reciprocal
  heads for order `-1` use the same proof.

The factored mode and orientation are selected by parameter tests only.
The head and quotient hypotheses describe the **domain of the written
answer**, not matching tests on `x`. A nonterminating Gauss/Appell
argument must be below 1 over ℝ and off `[1,∞)` over ℂ. A factor at
nonnegative integer order has no special-function argument cut, but
its zeros can still make the written quotient undefined. No result
extends a quotient across such a zero. Circular primitives containing
`I` have no claimed real meaning. A reversal of orientation is only
tried when the parameter guards select it; no piecewise real formula
is inferred from the two written complex formulas.

## 4. Termination and exceptional parameters

Measure each residual by the number of unprocessed angle heads, with
terminal forms ranked last. Normalization removes noncanonical heads;
if cancellation or an elementary split applies, each child also has
strictly fewer angle factors. A single normalized power leaves by a
released exponential-binomial route. The written Gauss and Appell
results have no residual integrals. None of these rules reintroduces
an original quotient or reciprocal pair into an integral.

No pole-only fallback is included. The uncovered simultaneous pole
loci in the ordinary and doubled coordinates are respectively
`-(p+q)/2 ± λ/(2 κ e)` and `-n/2 ± λ/(4 κ e)` both in
`{0,-1,-2,…}`. For the two-mode sum they are
`-n/2 ± λ/(2 κ e)` both in that set. The ledger also records parameter
choices at which only one orientation avoids a pole but the chosen
written quotient or special function has a cut. Zeros of the written
quotient and missing real interpretations are separate gaps, not
reasons to add a pole-only rule. No work input needs that fallback at
generic parameters. The parameter locus is proved in
`OSR/RubiExtension/Exponentials/ParameterCoverage.lean`; see
[condition witnesses](conditions.md) for examples.

The early hyperbolic rule for the matched weight and angle is separate
from the rules at the end of the circular and hyperbolic sections. It
covers 86621, where §2.3 #100 otherwise substitutes an exponential
coordinate and leaves an unsolved power of a Laurent binomial. Integer
orders stay with the release. No work input requires the pole-only
fallback at generic parameters; the simultaneous pole loci remain gaps.

The section files are `2.3.m`, `4.7.m`, and `6.7.m`. Keep the existing
rules first in the shared section files. Within the appended circular block,
keep equal-order cancellation before unequal-order normalizations, the
positive-integer reciprocal routing before the general sine/cosine rewrite,
and the elementary sum and preferred chart before their fallbacks. Placement
relative to the released rules is specified separately in the ledger.

## Lone circular reciprocal continuations

The single-reciprocal cut fallback belongs in `rubi-extension/4.7.m`, not
in this family. Work problem **73231** reduces to `W*Sin[u]^(-1/2)`, or
`W*Csc[u]^(1/2)` after moving the branch quotient outside the integral.
The shared fallback in `4.7.m` at `1ae55d35f` does not select this
order. The reciprocal product problems **73233** and **73236** can
also reach a single cosecant or secant at orders `q-p` when their chosen
normalization is written reciprocally. They depend on the shared rule
only in those specializations, when the written released Gauss result
is unavailable; equal orders instead leave the exponential weight.
For example, `u=-I v` or `u=Pi/2-I v` with real `v>0` places the
released cosecant or secant Gauss argument on the cut without a pole
of the source there. No new lone `Sec` or `Csc` terminal is added here.

The companion reciprocal chart currently selects strictly positive integer
orders. Thus its existence alone does not cover 73231 (`n=1/2`), and it
cannot be used for 73233 or 73236 at nonintegral `q-p`. A nonintegral
version needs the branch-preserving source-to-normalized quotient, not
just the power of the factored mode coefficient. Even in eligible integral
specializations the input to that rule must have the written reciprocal
head and a pure exponential weight after pulling out the constant factor.
For example, `u=2 Pi-I v` with `v>0` puts the released cosecant
argument on its cut while `Csc[u]=I/Sinh[v]`. The principal square
root has phase `Pi/4`; the alternate chart's factor
`(2 I)^(1/2) Exp[-I u/2] (1-Exp[-2 I u])^(-1/2)` has the opposite
sign. Simply loosening the integer selector would give the wrong
branch on this example.

The circular product normalizers now feed that chart for 73233 and
73236 when `q-p` is a positive integer. They remove the weight's
constant factor and leave exactly `Int[Exp[rate*x]*Csc[u]^(q-p),x]` or
its secant counterpart. `check_written_rules.py` composes each parsed
normalizer with the shared formula at `q-p=2` on the released cut and
checks the full derivative. This is not a Rubi runtime test. For `q=p`
the previous cancellation is unchanged. For 73231 (`q-p=1/2` in the
reciprocal form), and for nonintegral orders in 73233 and 73236, the
released cut remains a gap: the shared rule does not select such orders. The witness at `u=2 Pi-I v`
checks that the integer formula itself cannot be reused unchanged.
