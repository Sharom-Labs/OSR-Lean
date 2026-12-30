module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.UndefinedWrittenResult
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialInverseHyperbolic
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.InverseHyperbolicSecant
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.BranchCutConstants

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
private theorem arccsch_sample_source : ∀ᶠ z in 𝓝 (1 : ℂ),
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex
      rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted.varyingVariables (Function.update constantDivisorSample "x" z)
      rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted.body := by
  have h0 : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 := eventually_ne_nhds (by norm_num)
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

set_option linter.unusedSimpArgs false in
/-- The source has a value near `x=1` when `e=0`, but the printed result divides by `e`. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined
    (r := rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted) rfl (by decide)
    constantDivisorSample 1 (by simp [rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted]) ?_ ?_ h
  · exact arccsch_sample_source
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

/-- In the arccsch coordinate the residual has no inverse hyperbolic function or logarithm. -/
def rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution : CalculusRule :=
  { rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted with
    id := "integration.rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution"
    shape := .antiderivSubst
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .div
      (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .cosh (.var "x")))
      (.app2 .mul (.app1 .sinh (.var "x")) (.app2 .add (.var "e")
        (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .sinh (.var "x"))))))]
    substs := [("I1", .app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))] }

private theorem arccsch_substitution_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution.conditions rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution.body
      rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution.result rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution.integrals rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution, rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted, rubi07_05_01Rule013LinearInArccschOverLinearReduction]
  read_rule
  refine ⟨fun v => I.fn .arcsinh (env "c" * v)⁻¹, fun v => -1 * (env "c" *
      (I.root (1 + (env "c" * v)⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => -1,
    fun _ => rfl, fun _ _ => rfl, fun t _ hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have y0 : env "d" + env "e" * t ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsinh_reciprocal hu u0 hf
  have hs := V.sinh_arcsinh _ hf
  have hc := V.cosh_arcsinh _ hf
  simp only [hs, hc]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))),
    hasDerivAt_const _ _, ?_⟩
  have hyEq : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) / t := by
    field_simp
    ring
  refine ⟨⟨u0, hf⟩, ⟨L.fn.cosh_def _, ⟨L.fn.sinh_def _, L.fn.sinh_def _⟩, ?_⟩, ?_⟩
  · rw [hyEq]
    exact mul_ne_zero (inv_ne_zero u0) (div_ne_zero y0 t0)
  · rw [hyEq]
    generalize I.root _ 2 = S at *
    field_simp

/-- The arccsch coordinate applies on the entire complex written source. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution_holds_complex :
    rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  arccsch_substitution_holds InterpretationLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted_covered_by_variants_complex :
    rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted.CoveredByVariants [] [rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · exact ⟨.none, constantDivisorSample, 1, by simp [HeadInterpretation.Admits], by simp [rubi07_05_01Rule013LinearInArccschOverLinearReductionAsPrinted], arccsch_sample_source⟩
  · intro E _ env t h
    exact ⟨rubi07_05_01Rule013LinearInArccschOverLinearReductionByArccschSubstitution, List.mem_singleton_self _, h⟩

end OSR.Rubi
