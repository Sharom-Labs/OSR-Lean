module

public import OSR.Rubi.Chapter03.Section03_03.ProofsDenominatorConditions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight

@[expose] public noncomputable section

/-! # Affine substitution of logarithms without differentiating their arguments -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- The derivative comes entirely from the affine substitution, not the integrand. -/
theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_affine (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.conditions
      rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.body rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.result rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.integrals rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (N := "I1") (by decide) fun env hc => ?_
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hn
  have he := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at he
  refine ⟨fun _ => (env "e")⁻¹, fun v => env "d" + env "e" * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have h0 : env "g" * (env "d" + env "e" * v) * (env "e")⁻¹ = env "f" + env "g" * v := by
    field_simp
    linear_combination -he
  have h1 : (env "e" * env "h" + -(env "d" * env "i")) * (env "e")⁻¹ + env "i" * (env "d" + env "e" * v) * (env "e")⁻¹ = env "h" + env "i" * v := by
    field_simp
    ring
  simp only [h0, h1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact hn,
    hE "e" (by decide) (by decide)⟩, by tauto, env "e",
    by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), hn, ?_⟩
  simp [mul_comm (env "e")⁻¹, hn]

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_complex : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_affine InterpretationLaws.complex

/-- The derivative comes entirely from the affine substitution, not the integrand. -/
theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_affine (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.conditions
      rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.body rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.result rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.integrals rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (N := "I1") (by decide) fun env hc => ?_
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hn
  refine ⟨fun _ => (env "l")⁻¹, fun v => env "k" + env "l" * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have h0 : (env "d" * env "l" + -(env "e" * env "k")) * (env "l")⁻¹ + env "e" * (env "k" + env "l" * v) * (env "l")⁻¹ = env "d" + env "e" * v := by
    field_simp
    ring
  have h1 : (env "i" * env "l" + -(env "j" * env "k")) * (env "l")⁻¹ + env "j" * (env "k" + env "l" * v) * (env "l")⁻¹ = env "i" + env "j" * v := by
    field_simp
    ring
  simp only [h0, h1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "l" (by decide) (by decide)]; exact hn,
    hE "l" (by decide) (by decide)⟩, by tauto, env "l",
    by simpa using (hasStrictDerivAt_id v).const_mul (env "l"), hn, ?_⟩
  simp [mul_comm (env "l")⁻¹, hn]

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_complex : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_affine InterpretationLaws.complex

/-- Affine substitutions at a nonintegral order, with a constant logarithm on the cut. -/
def affineLogSubstitutionSample (s : String) : ℂ :=
  if s = "r" ∨ s = "p" then -(1/2) else if s = "c" then -1 else
  if s = "n" ∨ s = "m" ∨ s = "b" then 0 else 1

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_instance_complex :
    (∀ c ∈ rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex affineLogSubstitutionSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.varyingVariables
      (Function.update affineLogSubstitutionSample "x" v) rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, affineLogSubstitutionSample, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX] with v hv
    norm_num [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, affineLogSubstitutionSample, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.cpow_zero, Complex.cpow_one, hv]

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_instance_complex :
    (∀ c ∈ rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex affineLogSubstitutionSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.varyingVariables
      (Function.update affineLogSubstitutionSample "x" v) rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, affineLogSubstitutionSample, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX] with v hv
    norm_num [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate, affineLogSubstitutionSample, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.cpow_zero, Complex.cpow_one, hv]

end OSR.Rubi
