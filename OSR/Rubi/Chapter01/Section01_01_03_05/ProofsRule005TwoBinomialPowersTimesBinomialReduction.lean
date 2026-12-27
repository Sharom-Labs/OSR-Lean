module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_05.Lemmas.BinomialFactorReduction
import OSR.Rubi.Chapter01.Section01_01_03_05.Lemmas.ComplexIntegerExponents
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .real :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.real rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .complex :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.complex rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.var "b") (.var "e"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "n") (.var "q")) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12160
  description := "RUBI 1.1.3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative
open Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.complex.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    int_lt_of_interpretation_lt FieldInterpretation.complex_lt_ratCast_iff (by simpa using hpositive)
  have guard := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList,
    en, ep, eq, FieldInterpretation.toInt?_cast, Section01_01_03_05.complex_toInt_sub_one, Section01_01_03_05.complex_toInt_add_one, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Section01_01_03_05.complex_zpow_add_one _ p hU, ← zpow_pred_mul_self (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := zpow_pred_mul_self t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hnPred : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : FieldInterpretation.real.toInt? (env "n" + 1) = some (n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : FieldInterpretation.real.toInt? (env "p" + -1) = some (p + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : FieldInterpretation.real.toInt? (env "p" + 1) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : FieldInterpretation.real.toInt? (env "p" + 1 + -1) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : FieldInterpretation.real.toInt? (env "q" + -1) = some (q + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : FieldInterpretation.real.toInt? (env "q" + 1) = some (q + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : FieldInterpretation.real.toInt? (env "q" + 1 + -1) = some q :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have hpositive := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, ← Toolkit.real_zpow_add_neg_one_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #6: raising the exponent of `a + b x^n`. -/
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, ⟨⟨ha, hb⟩, hn0⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hC.self_of_nhds)).const_mul
    ((a * f + -(b * e)) * (a * b * n * (p + 1))⁻¹)).add (h1.const_mul ((a * b * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hC0
    (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * P.pow t n) p = U, P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #6: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.body
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_complex_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents
