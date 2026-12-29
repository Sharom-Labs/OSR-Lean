module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal-square-root rewrite needs a nonzero quadratic coefficient,
not a nonzero linear or constant coefficient. The repeated-root identity is
unchanged, including for a pure quadratic. -/
def rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient : CalculusRule where
  id := "integration.rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9508
  description := "RUBI 1.2.1.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#2"

theorem rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient.conditions rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient.body rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient.result
      rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have e : c * (a + b * x + c * x ^ 2) = (b * 2⁻¹ + c * x) ^ 2 := by grind
  have u0 := L.ne_zero_of_root_ne_zero hF.1 hF.2
  have w0 : b * 2⁻¹ + c * x ≠ 0 := by
    intro h
    have hc0 : c ≠ 0 := by grind
    apply u0
    apply (mul_eq_zero.mp ((show c * (a + b * x + c * x ^ 2) = 0 by rw [e, h]; simp)))
      |>.resolve_left hc0
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient_holds_real : rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient.HoldsForAllExponents .real :=
  rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient_holds_of_laws (InterpretationLaws.real)

theorem rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient_holds_complex : rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Version4_16Rule002OneOverSqrtQuadraticRewritingAtNonzeroQuadraticCoefficient_holds_of_laws (InterpretationLaws.complex)

end OSR.Rubi
