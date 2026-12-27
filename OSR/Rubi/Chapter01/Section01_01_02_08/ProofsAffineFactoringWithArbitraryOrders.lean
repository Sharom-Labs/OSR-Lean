module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Integer shifts in factored affine and quadratic integrands -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The factorization and one downward order shift use no positivity of `p`. -/
def rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest : CalculusRule :=
  { rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting with
    id := "integration.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:52"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)),
      .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.conditions rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.body
      rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.result rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest, rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hc, hd⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hL⟩ := hF
  have hL0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_add_neg_one p hA0]
  have factor : a + b * t ^ 2 = (c + d * t) * (a * c⁻¹ + b * t * d⁻¹) := by
    field_simp
    linear_combination -t * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  have hB0 : a * c⁻¹ + b * t * d⁻¹ ≠ 0 := right_ne_zero_of_mul (factor ▸ hA0)
  rw [factor]
  generalize a * c⁻¹ + b * t * d⁻¹ = B at *
  generalize c + d * t = C at *
  field_simp

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest_holds_real :
    rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "p" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.body := by
  norm_num [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest, rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest_holds_complex :
    rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "p" then -1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest.body := by
  norm_num [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingWithoutOrderTest, rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Both terms use the same lowered monomial order, which need not be an integer. -/
def rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest : CalculusRule :=
  { rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion with
    id := "integration.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:112"
    conditions := [.ne (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.conditions rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.body
      rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.result rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n, env "p" = p at *
  have hd := hcs
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨⟨⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC.mono fun v hv => K.defined_add_one hv⟩, hA⟩,
    ⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC⟩, hA⟩, fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hCn := K.ne_zero _ _ hC.self_of_nhds
  have hi := K.mul_pow_neg_one hd
  convert (h1.const_mul (P.pow d (-1))).add ((h2.const_mul (c * P.pow d (-1))).neg) using 1
  generalize P.pow d (-1) = Di at hi ⊢
  rw [K.pow_add_one n hCn, K.pow_eq_pow_mul_of_eq_add_nat hT m (m + -1) 1 (by push_cast; ring), pow_one]
  generalize P.pow t (m + -1) = X, P.pow (c + d * t) n = Y, P.pow (a + b * P.pow t 2) p = Z
  linear_combination (-(X * t * Y * Z)) * hi

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest_holds_real :
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k => if k = "d" then 1 else if k = "m" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.body := by
  norm_num [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest_holds_complex :
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k => if k = "d" then 1 else if k = "m" then -1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest.body := by
  norm_num [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionWithoutOrderTest, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- A constant affine factor can be pulled out at every monomial order. -/
def rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest : CalculusRule :=
  { rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase with
    id := "integration.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:112"
    conditions := [.eq (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.conditions rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.body
      rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.result rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase, exponentPlusOne, linearExpression, powerPOfAPlusBTimesXSquared,
    xPowerTimesPowerPOfAPlusBTimesXSquared, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  have hd : d = 0 := hcs
  subst d
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨hC.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow c n) using 1
  ring

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest_holds_real :
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k => if k = "d" then 0 else if k = "m" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.body := by
  norm_num [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase,
    linearExpression, powerPOfAPlusBTimesXSquared, xPowerTimesPowerPOfAPlusBTimesXSquared, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest_holds_complex :
    rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k => if k = "d" then 0 else if k = "m" then -1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest.body := by
  norm_num [rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCaseWithoutMonomialOrderTest, rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionConstantCase,
    linearExpression, powerPOfAPlusBTimesXSquared, xPowerTimesPowerPOfAPlusBTimesXSquared, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
