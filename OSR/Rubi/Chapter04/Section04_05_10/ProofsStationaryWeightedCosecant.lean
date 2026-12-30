module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules001To004
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public noncomputable section

/-! The affine-power cosecant recurrences need a nonzero phase slope. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private def stationaryWeightedCscSample (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ)/2 else if s = "k" then 2 else if s = "fz" then 0 else 1

private theorem csc_sample_sin : Complex.sin ((Real.pi : ℂ)/2 + 2*(Real.pi : ℂ)) = 1 := by
  rw [show (Real.pi : ℂ)/2 + 2*(Real.pi : ℂ) = ((Real.pi / 2 + 2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Real.sin_add_two_pi, Real.sin_pi_div_two, Complex.ofReal_one]

private theorem affine_sample_near : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The printed scalar tests hold at zero phase slope, but the displayed inverse slope is undefined. -/
theorem rubi04_05_10Rule001LinearPowerTimesCscReduction_not_holds_complex :
    ¬ rubi04_05_10Rule001LinearPowerTimesCscReduction.HoldsForAllExponentsWithHeads rubi04_05_10Rule001LinearPowerTimesCscReduction.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  obtain ⟨hi, hiD⟩ := imaginaryUnit_complex (by simp [rubi04_05_10Rule001LinearPowerTimesCscReduction.heads]) hE
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_05_10Rule001LinearPowerTimesCscReduction) rfl (by decide)
    stationaryWeightedCscSample 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · intro cond hcond
    simp only [rubi04_05_10Rule001LinearPowerTimesCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl | rfl | rfl | rfl <;>
      complex_defined [stationaryWeightedCscSample, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · filter_upwards [affine_sample_near] with v hv
    complex_defined [rubi04_05_10Rule001LinearPowerTimesCscReduction, stationaryWeightedCscSample, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hi, hiD, csc_sample_sin, Complex.sin_pi_div_two, hv, ArgumentsHaveValuesOffCuts, Expr.args, evalArgumentsWithPowers]
  · intro Φ
    complex_defined [rubi04_05_10Rule001LinearPowerTimesCscReduction, stationaryWeightedCscSample, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, assignmentWithIntegralValues, hi, hiD, ArgumentsHaveValuesOffCuts]

/-- The printed scalar tests hold at zero phase slope, but the displayed inverse slope is undefined. -/
theorem rubi04_05_10Rule003LinearPowerTimesCscReduction_not_holds_complex :
    ¬ rubi04_05_10Rule003LinearPowerTimesCscReduction.HoldsForAllExponentsWithHeads rubi04_05_10Rule003LinearPowerTimesCscReduction.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  obtain ⟨hi, hiD⟩ := imaginaryUnit_complex (by simp [rubi04_05_10Rule003LinearPowerTimesCscReduction.heads]) hE
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_05_10Rule003LinearPowerTimesCscReduction) rfl (by decide)
    stationaryWeightedCscSample 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · intro cond hcond
    simp only [rubi04_05_10Rule003LinearPowerTimesCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hcond
    rcases hcond with rfl | rfl | rfl | rfl <;>
      complex_defined [stationaryWeightedCscSample, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, intValue?_eq_some_iff]
  · filter_upwards [affine_sample_near] with v hv
    complex_defined [rubi04_05_10Rule003LinearPowerTimesCscReduction, stationaryWeightedCscSample, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hi, hiD, csc_sample_sin, Complex.sin_pi_div_two, hv, ArgumentsHaveValuesOffCuts, Expr.args, evalArgumentsWithPowers]
  · intro Φ
    complex_defined [rubi04_05_10Rule003LinearPowerTimesCscReduction, stationaryWeightedCscSample, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, assignmentWithIntegralValues, hi, hiD, ArgumentsHaveValuesOffCuts]

def stationaryWeightedCscRule (r : CalculusRule) (e : Expr) : CalculusRule :=
  let u := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
  let m := .app2 .add (.var "m") (.int 1)
  { r with
    id := r.id ++ "AtZeroPhaseSlope"
    shape := .antideriv
    conditions := r.conditions ++ [.eq (.var "fz") (.int 0)]
    integrals := []
    offCutComplex := []
    excluded := []
    result := .app2 .mul (.app1 .csc e) (.app2 .div (.pow u m) (.app2 .mul (.var "d") m)) }

private theorem affine_integral {c d t m A : ℂ} {j : ℤ} (hm : m = (j : ℂ))
    (hd : d ≠ 0) (hn : m + 1 ≠ 0) (hD : j < 0 → c + d * t ≠ 0) :
    HasDerivAt (fun v : ℂ => A * ((c+d*v) ^ (m+1) / (d*(m+1)))) ((c+d*t)^m * A) t := by
  have D := hasDerivAt_zpow_succ (((hasDerivAt_id t).const_mul d).const_add c) j hD
  convert (D.div_const (d*(m+1))).const_mul A using 1
  · ext v
    simp only [hm, ← Int.cast_one (R := ℂ), ← Int.cast_add, Complex.cpow_intCast, id_eq]
  · rw [hm, Complex.cpow_intCast]
    simp only [id_eq, mul_one]
    have hj : (j : ℂ) + 1 ≠ 0 := hm ▸ hn
    field_simp [hd, hj]
    <;> ring

private theorem shifted_affine_defined (u : ℂ) (j : ℤ)
    (h : u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ k : ℤ, (j : ℂ) = k) :
    u ∈ Complex.slitPlane ∨ u ≠ 0 ∧ ∃ k : ℤ, (j : ℂ) + 1 = k := by
  rcases h with h | ⟨h, _⟩
  · exact .inl h
  · exact .inr ⟨h, j + 1, by push_cast; rfl⟩

/-- Integrate the affine power with the stationary cosecant as its constant multiplier. -/
def rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope : CalculusRule := stationaryWeightedCscRule rubi04_05_10Rule001LinearPowerTimesCscReduction (.app2 .add (.var "e") (.app2 .mul (.var "k") (.const .pi)))

def rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope.heads : List HeadSemantics := rubi04_05_10Rule001LinearPowerTimesCscReduction.heads

theorem rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope_holds_complex :
    rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope.HoldsForAllExponentsWithHeads rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope.heads, rubi04_05_10Rule001LinearPowerTimesCscReduction.heads, Heads.imaginaryUnit], fun E hE => ⟨by simp [rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope, stationaryWeightedCscRule], ?_, ?_⟩⟩
  · simp [rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope, stationaryWeightedCscRule]
  · obtain ⟨hi, hiD⟩ := imaginaryUnit_complex (by simp [rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope.heads, rubi04_05_10Rule001LinearPowerTimesCscReduction.heads]) hE
    simp only [rubi04_05_10Rule001LinearPowerTimesCscReductionAtZeroPhaseSlope, stationaryWeightedCscRule, rubi04_05_10Rule001LinearPowerTimesCscReduction, CalculusRule.HoldsOnDomain]
    simp only [undefinedAtZerosOf, undefinedOnBranchCutsOf]
    intro env hc t hF
    have hd := hc (.ne (.var "d") (.int 0)) (by simp)
    have hm := hc (.int (.var "m")) (by simp)
    have hp := hc (.gt (.var "m") (.int 0)) (by simp)
    have hz := hc (.eq (.var "fz") (.int 0)) (by simp)
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] at hd hm hp hz
    obtain ⟨j, hj⟩ := hm
    have hn : env "m" + 1 ≠ 0 := by
      intro h
      have h' : env "m" = -1 := eq_neg_of_add_eq_zero_left h
      norm_num [h'] at hp
    have hs : ∀ᶠ v : ℂ in 𝓝 t,
        ((env "c" + env "d" * v ∈ Complex.slitPlane ∨ env "c" + env "d" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k) ∧
        Complex.sin (env "e" + env "k" * (Real.pi : ℂ)) ≠ 0) := by
      filter_upwards [hF] with v hv
      simpa [HasValueOffCuts, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, hz, hi, hiD, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, Expr.args,
        Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using hv
    refine ⟨?_, ?_⟩
    · filter_upwards [hs] with v hv
      have H := shifted_affine_defined (env "c" + env "d" * v) j (hj ▸ hv.1)
      rw [← hj] at H
      simpa [HasValueOffCuts, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, PrincipalDomain.complex, hd, hn] using And.intro hv.2 H
    · have hD : env "c" + env "d" * t ≠ 0 := hs.self_of_nhds.1.elim Complex.slitPlane_ne_zero And.left
      simpa [evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, hz, hi, ComplexFunctions.csc] using
        (affine_integral (A := 1 / Complex.sin (env "e" + env "k" * (Real.pi : ℂ))) hj hd hn (t := t) (fun _ => hD))

/-- Integrate the affine power with the stationary cosecant as its constant multiplier. -/
def rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope : CalculusRule := stationaryWeightedCscRule rubi04_05_10Rule003LinearPowerTimesCscReduction (.var "e")

def rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope.heads : List HeadSemantics := rubi04_05_10Rule003LinearPowerTimesCscReduction.heads

theorem rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope_holds_complex :
    rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope.HoldsForAllExponentsWithHeads rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope.heads, rubi04_05_10Rule003LinearPowerTimesCscReduction.heads, Heads.imaginaryUnit], fun E hE => ⟨by simp [rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope, stationaryWeightedCscRule], ?_, ?_⟩⟩
  · simp [rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope, stationaryWeightedCscRule]
  · obtain ⟨hi, hiD⟩ := imaginaryUnit_complex (by simp [rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope.heads, rubi04_05_10Rule003LinearPowerTimesCscReduction.heads]) hE
    simp only [rubi04_05_10Rule003LinearPowerTimesCscReductionAtZeroPhaseSlope, stationaryWeightedCscRule, rubi04_05_10Rule003LinearPowerTimesCscReduction, CalculusRule.HoldsOnDomain]
    simp only [undefinedAtZerosOf, undefinedOnBranchCutsOf]
    intro env hc t hF
    have hd := hc (.ne (.var "d") (.int 0)) (by simp)
    have hm := hc (.int (.var "m")) (by simp)
    have hp := hc (.gt (.var "m") (.int 0)) (by simp)
    have hz := hc (.eq (.var "fz") (.int 0)) (by simp)
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] at hd hm hp hz
    obtain ⟨j, hj⟩ := hm
    have hn : env "m" + 1 ≠ 0 := by
      intro h
      have h' : env "m" = -1 := eq_neg_of_add_eq_zero_left h
      norm_num [h'] at hp
    have hs : ∀ᶠ v : ℂ in 𝓝 t,
        ((env "c" + env "d" * v ∈ Complex.slitPlane ∨ env "c" + env "d" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k) ∧
        Complex.sin (env "e") ≠ 0) := by
      filter_upwards [hF] with v hv
      simpa [HasValueOffCuts, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, hz, hi, hiD, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, Expr.args,
        Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] using hv
    refine ⟨?_, ?_⟩
    · filter_upwards [hs] with v hv
      have H := shifted_affine_defined (env "c" + env "d" * v) j (hj ▸ hv.1)
      rw [← hj] at H
      simpa [HasValueOffCuts, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, PrincipalDomain.complex, hd, hn] using And.intro hv.2 H
    · have hD : env "c" + env "d" * t ≠ 0 := hs.self_of_nhds.1.elim Complex.slitPlane_ne_zero And.left
      simpa [evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, hz, hi, ComplexFunctions.csc] using
        (affine_integral (A := 1 / Complex.sin (env "e")) hj hd hn (t := t) (fun _ => hD))

end OSR.Rubi
