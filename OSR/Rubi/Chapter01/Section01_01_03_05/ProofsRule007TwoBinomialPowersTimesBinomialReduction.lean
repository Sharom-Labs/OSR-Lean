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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "n")) (.var "q")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.var "q") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0)]
  priority := 12124
  description := "RUBI 1.1.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#8"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, -, hb, hs⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA⟩, hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, Or.inl ⟨hb, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hs)
  convert (((((hasDerivAt_id' t).const_mul f).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 hC0)).mul_const (P.pow (b * (n * (p + q + 1) + 1)) (-1))).add
    (hΦ.const_mul (P.pow (b * (n * (p + q + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + q + 1) + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) (q - 1) = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * (Y * (c + d * (T * t))) * (e + f * (T * t)))) * hi

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .real :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.real rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.Holds .complex :=
  Section01_01_03_05.binomial_factor_linear_remainder_reduction_holds DerivativeLaws.complex rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative
open Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.complex.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.complex.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
  have eq := (FieldInterpretation.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[0]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    int_lt_of_interpretation_lt FieldInterpretation.complex_lt_ratCast_iff (by simpa using hpositive)
  have guard := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList,
    en, ep, eq, FieldInterpretation.toInt?_cast, Section01_01_03_05.complex_toInt_sub_one, Section01_01_03_05.complex_toInt_add_one, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Section01_01_03_05.complex_zpow_add_one _ p hU, ← zpow_pred_mul_self (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := zpow_pred_mul_self t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn] at hh
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hp] at hh
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hq] at hh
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
  have hpositive := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[0]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate])
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, ← Toolkit.real_zpow_add_neg_one_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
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
/-- #8: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.body
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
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

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_complex_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents
