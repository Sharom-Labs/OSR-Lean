module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def Section04_01_03_01.sampleWithDNegativeOne (s : String) : ℝ :=
  if s = "d" then -1 else if s = "a" then 2 else if s = "b" then 3
  else if s = "e" then -(Real.pi / 6) else if s = "A" ∨ s = "B" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "m") (.int 2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13589
  description := "RUBI 4.1.3.1 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):34" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#34"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + (-1*1)) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard0 := hcs (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard0
  have guard1 := hcs (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have guard2 := hcs (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard3 := hcs (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[3]!) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard3
  have bound3 : m < -1 := by exact_mod_cast guard3
  have guard4 := hcs (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[4]!) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have bound4 : 0 < n := by exact_mod_cast guard4
  have guard5 := hcs (rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[5]!) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m := by grind -ring
  have power0_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) m 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m = W0
  have dom1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by grind -ring
  have power1_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (-1)) * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) (n + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (-1)) = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.3.1 #34: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.body
      rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
  grind

theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.3.1 #33: splitting into two integrals. -/
theorem rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion.conditions
      rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion.body rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion.result
      rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬a + -b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∧ ¬I.root
    (c + d * I.sin (e + f * x)) 2 = 0 ∨ P.powDefined (I.root (a + b * I.sin (e + f * x)) 2 * I.root
    (c + d * I.sin (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize I.root (a + b * I.sin (e + f * t)) 2 = z1 at *
  generalize I.root (c + d * I.sin (e + f * t)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  have hbda_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbda0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : a + -b = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  grind

theorem rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion_holds_real : rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion_holds_complex : rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule033ThreePowersOfLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction, rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction, rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real_integer_exponents : rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction, rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents
