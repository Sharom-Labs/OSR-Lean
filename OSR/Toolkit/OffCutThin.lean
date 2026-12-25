module

public import OSR.HeadSemantics

@[expose] public section

/-! # Exclusions over ℝ that contain no interval

`CalculusRule.HoldsForAllExponentsWithHeads` over ℝ asks only that some interval is left (`BranchCutsLeaveAPoint`), because a branch cut is an
interval there.  Some rules leave out less.  For `arcsin(u)` with a differentiable `u` that is constant
near no point, the points left out are those with `u = 1` or `u = -1`, and they contain no interval.
They need not be isolated: `u = 1 - x^4 sin(1/x)^2` takes the value `1` at points that accumulate at `0`.
So `CalculusRule.excluded` cannot leave them out.  `CalculusRule.OffCutThinReal` says over ℝ what `CalculusRule.HoldsForAllExponentsWithHeads` says
over ℂ, where such a rule counts as proved.

The exporter looks for the theorem `<rule>_offCutThin_real` (`OSRExport/Discovery.lean`) and then writes
the exclusion as `osr1#off_cut_real_thin` instead of `osr1#off_cut_real`. -/

namespace OSR.Calculus

open OSR.FractionalPower Filter Topology

/-- Over ℝ the points that `CalculusRule.offCutReal` leaves out contain no interval: near every point where
the integrand is defined there are covered points as close as one likes. -/
def CalculusRule.OffCutThinReal (hs : List HeadSemantics) (r : CalculusRule) : Prop :=
  ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
    r.x r.conditions r.body r.offCutReal

/-- What contains no interval leaves an interval. -/
theorem BranchCutsAreThin.branchCutsLeaveAPoint {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {x : String} {cs : List Condition} {F : Expr} {es : List Expr} (h : BranchCutsAreThin I P x cs F es) :
    BranchCutsLeaveAPoint I P x cs F es :=
  fun env hc ⟨t, ht⟩ => (h env hc t ht).exists

end OSR.Calculus
