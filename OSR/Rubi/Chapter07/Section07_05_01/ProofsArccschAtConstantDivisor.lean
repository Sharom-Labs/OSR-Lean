module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
import OSR.Toolkit.UndefinedWrittenResult
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialInverseHyperbolic

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The literal printed selector tests only independence from `x`. -/
def rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted : CalculusRule :=
  { rubi07_05_01Rule013LinearInArccschOverLinearReduction with
    id := "integration.rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted"
    conditions := []
    offCutComplex := [] }

private def constantDivisorSample (s : String) : ℂ := if s = "e" then 0 else 1

set_option linter.unusedSimpArgs false in
/-- The source has a value near `x=1` when `e=0`, but the printed result divides by `e`. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined
    (r := rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted) rfl (by decide)
    constantDivisorSample 1 (by simp [rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted]) ?_ ?_ h
  · have h0 : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 := eventually_ne_nhds (by norm_num)
    have hC : ContinuousAt (fun z : ℂ => (z ^ 2)⁻¹ + 1) 1 := by fun_prop (disch := norm_num)
    have hp : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < ((z ^ 2)⁻¹ + 1).re :=
      (Complex.continuous_re.continuousAt.comp hC).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h0, hp] with z hz hp
    norm_num [rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted,
      rubi07_05_01Rule013LinearInArccschOverLinearReduction, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      constantDivisorSample, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,

      Complex.mem_slitPlane_iff, hz, hp]
    exact Or.inl (by simpa [Complex.inv_re] using hp)
  · intro Φ
    norm_num [rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted,
      rubi07_05_01Rule013LinearInArccschOverLinearReduction, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      constantDivisorSample, assignmentWithIntegralValues, Function.update, intValue?_eq_some_iff,
      Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff]

/-- Integration by parts against `x` when the affine denominator is constant. -/
def rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope : CalculusRule :=
  { rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted with
    id := "integration.rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope"
    conditions := [.eq (.var "e") (.int 0)]
    result := .app2 .add (.app2 .mul (.var "x") rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted.body)
      (.app2 .mul (.app2 .div (.var "b") (.app2 .mul (.var "c") (.var "d"))) (.var "I1"))
    integrals := [("I1", .pow (.app2 .mul (.var "x") (.app2 .root
      (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-2)))) (.int 2))) (.int (-1)))] }

set_option linter.unusedSimpArgs false in
private theorem arccsch_zero_slope_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope.conditions rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope.body
      rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope.result rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope.integrals := by
  intro env hc t hF
  simp [rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope, rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted, rubi07_05_01Rule013LinearInArccschOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF
  have hf := hF.mono fun v hv => hv.1.2
  have hr := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + ((env "c" * x)⁻¹)^2) hf (fun x => by ring)
  have hne (u : 𝕜) (h : u ≠ 0 ∨ P.powDefined u (-1)) : u ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hcn := hne (env "c" * t) (hF.self_of_nhds.1.1.imp (fun h => mul_ne_zero h.1 h.2) id)
  have hd := hne _ hF.self_of_nhds.2
  have ht := right_ne_zero_of_mul hcn
  have hconst := left_ne_zero_of_mul hcn
  have hs := hr.2.self_of_nhds
  have hpow (u : 𝕜) : P.pow u (-2) = (u⁻¹)^2 := by
    rw [show (-2 : 𝕜) = ((-2 : ℤ) : 𝕜) by norm_num, K.pow_int]; simp [zpow_neg, inv_pow]
  simp only [hpow, hc, zero_mul, add_zero]
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · filter_upwards [hF, hr.1, hr.2] with x hx hR hs
    have hh := hne (env "c" * x) (hx.1.1.imp (fun h => mul_ne_zero h.1 h.2) id)
    exact ⟨⟨.inl ⟨hconst, right_ne_zero_of_mul hh⟩, hR⟩, .inl ⟨right_ne_zero_of_mul hh, hs⟩⟩
  · exact hF.mono fun _ hx => ⟨hx, hconst, hd⟩
  · have hA := (ic.hasDerivAt_arcsinh hf.self_of_nhds (r := 1 + ((env "c" * t)⁻¹)^2) (by ring)).comp t
      (((hasDerivAt_id' t).const_mul (env "c")).fun_inv hcn)
    have hg := (((hA.const_mul (env "b")).const_add (env "a")).mul_const (env "d")⁻¹)
    refine (((hasDerivAt_id' t).fun_mul hg).fun_add (hΦ.const_mul (env "b" / (env "c" * env "d")))).congr_deriv ?_
    simp only [Function.comp_apply]

    field_simp
    ring

/-- The constant-divisor chart needs no complex cut beyond the source arccsch. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope_holds_complex :
    rubi07_05_01Rule013LinearInArccschOverLinearReductionAtZeroSlope.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  exact arccsch_zero_slope_holds _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
