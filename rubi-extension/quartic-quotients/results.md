# Quartic quotient extension: results

The rules extend Rubi §§1.2.2.7–8. They retain released direct and
degenerate results ahead of the new reductions. No new special-function
head is used. A successful corpus replay means that the written rule
matched and the resulting primitive differentiated to the written input
at the stated test points. It is not a claim of coverage of every
parameter component, or of precedence in a full released dispatcher.

## Proofs and receiving terminals

- The conic rules send the even weight to the rational chart
  `x/Sqrt[d+e*x²]`. `ConicRule.lean` checks this substitution against the
  literal patterns. The replay integrates the actual substituted rational
  fraction by exact partial fractions, including the repeated-root probe.
- The elliptic rules carry the signed sheet into `u=1/(d+e*x²)`.
  `ReciprocalWritten.lean` proves the phase quotient locally constant and
  identifies the written weight with the polynomial-fraction weight.
  `ReciprocalSplitRoots.lean` proves the written rules, whose residual has
  one root for the linear factor and one for the quadratic. With both under
  one root, the released rules did not finish it with symbols for coefficients.
  The rules of `1.2.1.3.m` (`SplitLinearPoles.lean` and
  `SplitQuadraticFromPole.lean`) take a pole apart from half-integer orders
  below −1, for which 1.2.1.3 has no released rule;
  [`check_split_poles.py`](check_split_poles.py) checks both steps.
  `SplitFraction.lean` and `ConjugateTerminal.lean` construct the fractions;
  `ReciprocalReceiver.lean` links the real split, real conjugate-pair, and
  complex split cubic primitives to the written pullback. The shared cubic
  Hermite reducer takes out branch poles and polynomial excess before the
  Legendre terms. The only possible nonbranch residue is at `u=0`; the
  replay omits a moment when its coefficient vanishes. `RealCenter.lean`
  glues a fixed positive-sheet primitive through a regular real origin;
  `ComplexCenter.lean` uses the signed Legendre coordinate through a
  regular complex origin. The divided downvalue is used only off the
  origin. No endpoint gluing is claimed for a genuine source pole.
- The symbolic rules split the rational quartic factor, then use the
  existing centered `AppellF1` terms. A zero coefficient is omitted, and a
  root with two zero coefficients contributes no Appell cut. The original
  source denominator must still be nonzero. The regression with a dormant
  pole differentiates beyond its inactive cut. Resonant orders do not
  enter the symbolic rule.

## Replay and overlap

Run [`scripts/check_quartic_quotient_witnesses.py`](../../scripts/check_quartic_quotient_witnesses.py)
with SymPy and mpmath. `--replay-work` matched all 146 work inputs and
checked 676 derivatives: 10 conic, 132 elliptic and 4 symbolic inputs.
Of the elliptic witnesses, 79 returned nonzero ordinary residues and 53
returned zero. The named witnesses also check the real conjugate-pair
terminal, the repeated conic factor, complex Appell with irreducible real
quartic factor, high branch-pole reduction and two-sided signed branches.
The numerical derivative checks use 65 decimal digits and never consult
stored antiderivatives. The shared reduction handles the input orders;
no work input needs its own downvalue.

`--overlap-audit` found **no direct match** with the comparable extensions
in §§1.1.2.5–6 and §§1.2.2.3–4 on the work fixtures; none has been counted
twice. The literal grade-A shape scan yielded these candidate IDs:
**39347–39354, 39479–39494**. All 24 are singular in the `t` curve and none
matched a new downvalue. There were consequently no affected released IDs
requiring derivative replay. This audit checks direct matches, not paths
that can arise only after another rule rewrites an input.

## Frozen holdout

The rules and probes were frozen at `cfbb4a0` before opening the 21 hash-zero
inputs. The single replay matched 20 and checked 100 derivatives:

- Conic: **39363, 39505**.
- Elliptic: **39444–39448, 39450, 39457–39458, 39569–39572, 39580,
  39656–39657, 39681, 39687–39688**.
- Open: **39637**. Its binomial exponent is the integer `−1`, while the
  quartic exponent is `−1/2`, and its original even monomial has a pole.
  The frozen reciprocal rule needs two strict half-orders; the conic and
  symbolic rules require quartic order `−2`. No rule was added using this
  holdout.

## Remaining domains

The four symbolic work inputs **39468, 39472, 39600, 39604** retain an
open real slice when the quartic in `x²` is irreducible and the binomial
order is generic. A conjugate pair of complex Appell calls is not a real
terminal in the existing language. Exterior intervals with `d≤0`, or
beyond an active centered Appell cut, also lie outside this chart. The
principal-complex result requires the written cut conditions, and the
elliptic terminal additionally needs a valid local Legendre chart. The
squarefree reciprocal rule does not take over singular limits from
released rules; it does not claim a new closure for every such limit.
These are chart and dispatch limits, not non-expressibility results.
