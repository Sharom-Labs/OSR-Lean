module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules051To096WithHyperbolicFunctionsOfOtherArguments
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section
noncomputable section

/-! # Rewriting quadratic hyperbolic denominators. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests : CalculusRule := { rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion with
  id := "integration.rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:8"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests.conditions
      rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests.body rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests.result
      rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests.integrals := by
  intro env hcs t hF
  simp [rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests, rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (c + d * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (c + d * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (c + d * t)) n /
    (I.fn UnaryOperation.sinh (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 h2 hp1
  generalize P.pow (I.fn UnaryOperation.sinh (c + d * t)) (n + (-2)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (c + d * t)) n = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1 = z5 at *
  field_simp
  subst hz1 hz5
  grind

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests_holds_real : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .real :=
  rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests_holds_complex : rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule008LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithoutOrderOrIntegerTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests : CalculusRule := { rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting with
  id := "integration.rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:73"
  conditions := [] }

theorem rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests_holds_of_laws
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests.conditions
      rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests.body rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests.result rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests, rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  let z := d + e * x
  have hdouble : I.fn .cosh (2 * d + 2 * e * x) = I.fn .cosh z ^ 2 + I.fn .sinh z ^ 2 := by
    rw [show 2 * d + 2 * e * x = z + z by dsimp [z]; ring, L.cosh_add]
    ring
  have heq : 2 * a + b + -c + (b + c) * I.fn .cosh (2 * d + 2 * e * x) =
      2 * (a + b * I.fn .cosh z ^ 2 + c * I.fn .sinh z ^ 2) := by
    rw [hdouble]
    linear_combination (c - b) * L.fn.hsq z
  dsimp [z] at heq
  rw [heq]
  have h0 : a + b * I.fn .cosh (d + e * x) ^ 2 + c * I.fn .sinh (d + e * x) ^ 2 ≠ 0 := by tauto
  refine ⟨⟨hF.1, L.cosh_defined _, mul_ne_zero two_ne_zero h0⟩, ?_⟩
  field_simp

theorem rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests_holds_real : rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests_holds_of_laws .real

theorem rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests_holds_complex : rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule075LinearPowerOverSumOfCoshAndSinhRewritingWithoutSelectionTests_holds_of_laws .complex

end OSR.Rubi
