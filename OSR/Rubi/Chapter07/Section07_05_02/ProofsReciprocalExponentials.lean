module

public import OSR.FractionalPower.PrincipalValues.RulesWithEqualIntegrands

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.InverseHyperbolicExpPowers
import OSR.Toolkit.ExponentialInverseHyperbolic

@[expose] public section

/-! # Exponentials of reciprocal inverse hyperbolic functions at unrestricted powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.pow (.var "u") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.pow (.var "u") (.int (-1)))) (.int 2)))) (.var "n")))]
    conditions := [] }

private theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (hc : ArccoshDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arccosh z →
      P.powDefined (I.exp (I.fn .arccosh z)) n ∧
      P.pow (I.exp (I.fn .arccosh z)) n = I.exp (n * I.fn .arccosh z)) :
    rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent, rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨hr, hr2, _⟩ := hc.root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arccosh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real ArccoshDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arcosh z) n

/-- For every constant `u ≠ 0`, also with `1/u` on the cut of `arccosh`. -/
theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex := by
  refine holdsForAllExponents_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun env _ v hF => ?_
  simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent, rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] at hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have e := exp_mul_arccosh_complex (PowerExtension.complex.pow (env "u") (-1)) (env "n")
  exact ⟨⟨⟨hF, h2⟩, e.1⟩, e.2⟩

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .root (.app2 .add (.int 1) (.pow (.pow (.var "u") (.int (-1))) (.int 2))) (.int 2))) (.var "n")))]
    conditions := [] }

private theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arcsinh z →
      P.powDefined (I.exp (I.fn .arcsinh z)) n ∧
      P.pow (I.exp (I.fn .arcsinh z)) n = I.exp (n * I.fn .arcsinh z)) :
    rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent, rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨hr, _⟩ := ic.arcsinh_root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arcsinh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arsinh z) n

/-- For every constant `u ≠ 0`, also with `1/u` on the cut of `arcsinh`. -/
theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex := by
  refine holdsForAllExponents_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun env _ v hF => ?_
  simp [rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent, rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] at hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have e := exp_mul_arcsinh_complex (PowerExtension.complex.pow (env "u") (-1)) (env "n")
  simp only [PowerDerivativeLaws.complex.pow_two] at hF ⊢
  exact ⟨⟨⟨hF, h2⟩, e.1⟩, e.2⟩

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.pow (.var "u") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.pow (.var "u") (.int (-1)))) (.int 2)))) (.var "n"))))]
    conditions := [] }

private theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (hc : ArccoshDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arccosh z →
      P.powDefined (I.exp (I.fn .arccosh z)) n ∧
      P.pow (I.exp (I.fn .arccosh z)) n = I.exp (n * I.fn .arccosh z)) :
    rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent, rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hm, hu, hf⟩ := hF
  obtain ⟨hr, hr2, _⟩ := hc.root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arccosh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real ArccoshDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arcosh z) n

/-- For every constant `u ≠ 0`, also with `1/u` on the cut of `arccosh`. -/
theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex := by
  refine holdsForAllExponents_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun env _ v hF => ?_
  simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent, rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] at hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have e := exp_mul_arccosh_complex (PowerExtension.complex.pow (env "u") (-1)) (env "n")
  exact ⟨⟨hF.1, ⟨hF.2, h2⟩, e.1⟩, .inl e.2⟩

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .root (.app2 .add (.int 1) (.pow (.pow (.var "u") (.int (-1))) (.int 2))) (.int 2))) (.var "n"))))]
    conditions := [] }

private theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arcsinh z →
      P.powDefined (I.exp (I.fn .arcsinh z)) n ∧
      P.pow (I.exp (I.fn .arcsinh z)) n = I.exp (n * I.fn .arcsinh z)) :
    rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent, rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hm, hu, hf⟩ := hF
  obtain ⟨hr, _⟩ := ic.arcsinh_root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arcsinh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arsinh z) n

/-- For every constant `u ≠ 0`, also with `1/u` on the cut of `arcsinh`. -/
theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex := by
  refine holdsForAllExponents_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun env _ v hF => ?_
  simp [rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent, rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] at hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have e := exp_mul_arcsinh_complex (PowerExtension.complex.pow (env "u") (-1)) (env "n")
  simp only [PowerDerivativeLaws.complex.pow_two] at hF ⊢
  exact ⟨⟨hF.1, ⟨hF.2, h2⟩, e.1⟩, .inl e.2⟩

end OSR.Rubi
