module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 2),
    .or (.int (.var "m")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.int (.var "m")) (.ge (.int (-1)) (.var "n")),
    .or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n")),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 18664
  description := "RUBI 4.5.1.2 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:55" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#55"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*2)) + -1) : ℝ) = some (m - 3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*3)) : ℝ) = some (m - 3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have bound1 : 2 < m := by nextBound guard1
  have guard8 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[8]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard8
  have guard7 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[7]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard7
  have nlt : n < 0 := by
    rcases guard7 with h | h
    all_goals first | omega | (norm_cast at h; omega)

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-3)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-3)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-2)) = (m + (-3))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-3)) 1 dom0)
  have power0_3 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-3)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-3))+(3:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-3)) 3 dom0)
  try simp only [power0_1, power0_3]
  generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-3)) = W0
  have dom1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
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
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #54: rewriting as another integral. -/
theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.conditions
      rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.body
      rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.result rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_off_all_cuts : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.1.2 #55 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.conditions rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.body rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.result rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.conditions ++ []) rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.body rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.result
      rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction] at hc h0
  clear hF h
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.Holds .real :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_real

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_complex_integer_exponents : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.Holds .complex :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_off_all_cuts

end

/-- 4.5.1.2 #55: lowering `m` by 3 and raising `n` by 1. -/
theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
      rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, Toolkit.pow_add_neg_three K _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.or (.int (.var "m")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.or (.int (.var "m")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction_holds_real_integer_exponents : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.or (.int (.var "m")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents
