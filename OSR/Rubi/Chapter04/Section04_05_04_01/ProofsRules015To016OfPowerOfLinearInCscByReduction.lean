module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "m"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "m"))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .gt (.app2 .mul (.int 2) (.var "m")) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13714
  description := "RUBI 4.5.4.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):16" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard2 := hcs (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard2
  have bound2 : 0 < m := guard2
  have guard3 := hcs (rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard3

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion
  _root_.OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.1 #15: rewriting as another integral. -/
theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * C * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_off_all_cuts : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.1 #15 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions ++ []) rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.result
      rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real

theorem rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex_integer_exponents : rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .complex :=
  rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_off_all_cuts

end

/-- 4.5.4.1 #16: lowering `m` by 1. -/
theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents
