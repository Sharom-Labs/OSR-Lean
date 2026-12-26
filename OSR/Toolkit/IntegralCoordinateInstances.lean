module

public import OSR.Toolkit.ReciprocalCutInstances
import OSR.Toolkit.BranchCuts

@[expose] public section
noncomputable section

/-! # Negative-axis witnesses retaining a second cut -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

def integralCoordinateEnv (s : String) : ℂ :=
  if s = "n" then 3 else if s = "mn" then -3 else if s = "r" then 5 else if s = "s" then 7 else 1

/-- A witness outside the old coordinate cut, satisfying the one retained cut in a neighborhood. -/
def IntegralRetainedCutPoint (r : CalculusRule) (cut : Expr) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P integralCoordinateEnv c) ∧
  (∀ᶠ u in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update integralCoordinateEnv "x" u)
    (undefinedOnBranchCutsOf r.body r.offCutComplex)) ∧
  evalWithPowers I P (Function.update integralCoordinateEnv "x" (-1)) cut ∉ Complex.slitPlane

theorem integral_retained_cut_point {r : CalculusRule} {cut e : Expr} (he : r.offCutComplex = [e])
    (ha : AnalyticPowerExpression "x" r.body) (hb : AnalyticPowerExpression "x" e) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let ρ := Function.update integralCoordinateEnv "x" (-1)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P integralCoordinateEnv c) →
    DefinedWithPowers I P ρ r.body → DefinedWithPowers I P ρ e →
    evalWithPowers I P ρ e ∈ Complex.slitPlane → evalWithPowers I P ρ cut ∉ Complex.slitPlane →
    IntegralRetainedCutPoint r cut := by
  intro I P ρ hc hF hE hv hcut
  refine ⟨hc, ?_, hcut⟩
  obtain ⟨hEa, hEd⟩ := hb.local_complex integralCoordinateEnv (-1) hE
  filter_upwards [(ha.local_complex integralCoordinateEnv (-1) hF).2, hEd,
    hEa.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hv)] with u hu hd hv
  refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hu, ?_⟩
  intro d hmem
  rw [he] at hmem
  obtain rfl := List.mem_singleton.1 hmem
  exact ⟨hd, hv⟩

end OSR.Toolkit
