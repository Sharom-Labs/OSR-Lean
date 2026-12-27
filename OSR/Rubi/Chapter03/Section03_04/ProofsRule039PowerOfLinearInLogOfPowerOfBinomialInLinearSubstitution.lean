module

public import OSR.Rubi.Chapter03.Section03_04.ProofsRules028To040
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.x rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.conditions
        rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.body rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.result rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.integrals
        rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "g"))⁻¹, fun v => (env "f") + (env "g") * v, fun v hF => ?_⟩
  simp only [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "g" (by decide) (by decide)]; exact h0,
    hE "g" (by decide) (by decide)⟩, by
        tauto, (env "g"), by simpa using (hasStrictDerivAt_id v).const_mul (env "g"), h0, ?_⟩
  field_simp

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_complex : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

/-- An affine change of variable needs only the slope in the written divisor. -/
def rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution with
    id := "integration.rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:28"
    conditions := [.ne (.var "g") (.int 0)] }

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.x rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.conditions
        rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.body rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.result rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.integrals
        rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "g"))⁻¹, fun v => (env "f") + (env "g") * v, fun v hF => ?_⟩
  simp only [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope, rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "g" (by decide) (by decide)]; exact h0,
    hE "g" (by decide) (by decide)⟩, by
        tauto, (env "g"), by simpa using (hasStrictDerivAt_id v).const_mul (env "g"), h0, ?_⟩
  field_simp

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst InterpretationLaws.complex

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_real : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst InterpretationLaws.real

/-- A zero binomial slope with nonintegral inner and outer orders. -/
def affineBinomialSubstitutionSample {K : Type} [Field K] (s : String) : K :=
  if s = "n" then 1/2 else if s = "q" then -(1/2) else if s = "b" ∨ s = "e" then 0 else 1

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_instance_real :
    (∀ c ∈ rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.conditions, ConditionHoldsWithPowers .real .real affineBinomialSubstitutionSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update affineBinomialSubstitutionSample "x" v) rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope, affineBinomialSubstitutionSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v h
    have hv := add_pos zero_lt_one h
    norm_num [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope, rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution, affineBinomialSubstitutionSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.one_rpow, hv]

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope_instance_complex :
    (∀ c ∈ rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex affineBinomialSubstitutionSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.varyingVariables (Function.update affineBinomialSubstitutionSample "x" v) rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope, affineBinomialSubstitutionSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionWithNonzeroSlope, rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitution, affineBinomialSubstitutionSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_cpow, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

end OSR.Rubi
