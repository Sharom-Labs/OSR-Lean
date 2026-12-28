module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Pulling a constant quadratic power out of an integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A constant quadratic can leave the integral for any defined power. -/
def rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder : CalculusRule := { rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase with
  id := "integration.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:1"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.var "c") (.int 0)] }

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.conditions
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.body rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.result
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder, rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase, Toolkit.powerMOfLinearDE, Toolkit.aPowerP,
    Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨h0, rfl⟩ := hcs
  obtain rfl : b = 0 := by simpa using h0
  simp only [zero_mul, add_zero] at hF ⊢
  refine ⟨hF.1, fun Φ hΦ => ⟨hF.2.self_of_nhds, ?_⟩⟩
  simpa only [mul_comm] using hΦ.const_mul (P.pow a p)

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_real : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_complex : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
