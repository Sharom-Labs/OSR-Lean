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

def integralEvenCoordinateEnv (s : String) : ℂ :=
  if s = "n" then 4 else if s = "n2" then 8 else if s = "mn" then -4 else
    if s = "q" then 2 else if s = "r" then 6 else 1

/-- A witness outside the old coordinate cut, satisfying the one retained cut in a neighborhood. -/
def IntegralRetainedCutPoint (r : CalculusRule) (cut : Expr)
    (env : String → ℂ := integralCoordinateEnv) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
  (∀ᶠ u in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" u)
    (undefinedOnBranchCutsOf r.body r.offCutComplex)) ∧
  evalWithPowers I P (Function.update env "x" (-1)) cut ∉ Complex.slitPlane

theorem integral_retained_cut_point_of_near {r : CalculusRule} {cut e : Expr}
    {env : String → ℂ} (he : r.offCutComplex = [e])
    (hb : AnalyticPowerExpression "x" e) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let ρ := Function.update env "x" (-1)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    (∀ᶠ u in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" u) r.body) →
    DefinedWithPowers I P ρ e →
    evalWithPowers I P ρ e ∈ Complex.slitPlane → evalWithPowers I P ρ cut ∉ Complex.slitPlane →
    IntegralRetainedCutPoint r cut env := by
  intro I P ρ hc hF hE hv hcut
  refine ⟨hc, ?_, hcut⟩
  obtain ⟨hEa, hEd⟩ := hb.local_complex env (-1) hE
  filter_upwards [hF, hEd,
    hEa.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hv)] with u hu hd hv
  refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hu, ?_⟩
  intro d hmem
  rw [he] at hmem
  obtain rfl := List.mem_singleton.1 hmem
  exact ⟨hd, hv⟩

theorem integral_retained_cut_point {r : CalculusRule} {cut e : Expr}
    {env : String → ℂ} (he : r.offCutComplex = [e])
    (ha : AnalyticPowerExpression "x" r.body) (hb : AnalyticPowerExpression "x" e) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let ρ := Function.update env "x" (-1)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P ρ r.body → DefinedWithPowers I P ρ e →
    evalWithPowers I P ρ e ∈ Complex.slitPlane → evalWithPowers I P ρ cut ∉ Complex.slitPlane →
    IntegralRetainedCutPoint r cut env := by
  intro I P ρ hc hF
  exact integral_retained_cut_point_of_near he hb hc (ha.local_complex env (-1) hF).2

/-- The sample stays away from the coordinate zero and within the radicand slit plane. -/
theorem integral_coordinate_sample_near {f : ℂ → ℂ} (h : Continuous f) (hf : f (-1) ∈ Complex.slitPlane) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ≠ 0 ∧ f z ∈ Complex.slitPlane :=
  (continuous_id.continuousAt.eventually_ne (by norm_num)).and
    (h.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hf))

end OSR.Toolkit
