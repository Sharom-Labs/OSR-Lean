module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules005To016
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 13506
  description := "RUBI 4.5.10 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:9" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#9"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx16 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx17 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  have guard0 := hcs (rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate])
  norm_num [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard0
  have bound0 : n < -1 := by nextBound guard0
  have guard1 := hcs (rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate])
  norm_num [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard1
  have bound1 : 1 < m := by nextBound guard1
  have guard2 := hcs (rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate])
  norm_num [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard2

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "c" + (env "d" * t))^(m + (-1)) = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 1 dom0)
  have power0_2 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "c" + (env "d" * t))^(m + (-2)) = W0
  have dom1 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  have power1_3 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = (n + (-1))+(3:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 3 dom1)
  try simp only [power1_1, power1_2, power1_3]
  generalize (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.10 #10: the prefactor `(b sin)ⁿ (b csc)ⁿ` is locally constant. -/
theorem rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting_holds_real : rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting.conditions
    rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting.body rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting.result
      rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h2, h1, hd⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.sin (e + f * x)) n := hd.mono
    fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨h2, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨hn, h1, hd⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (b * FieldInterpretation.real.sin (e + f * t)) n = W at n1 ⊢
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_05_10Rule008LinearTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_10Rule005LinearPowerTimesCscSquaredReduction
  _root_.OSR.Rubi.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy
  _root_.OSR.Rubi.rubi04_05_10Rule006LinearTimesCscPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.10 #9: splitting into two integrals. -/
theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.conditions
      rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.body
      rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.result rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb3q := hb3.mono fun x h => K.defined_add_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3p := hb3.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.2.2.1, h])
  have hb3c := left_ne_zero_of_mul hb30
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1m.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).mul hc).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb30, K.pow_add_two _ hb30, K.pow_add_neg_two _
    hb10]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * t = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb10 hb30 hb3c tri hs0
  grind

theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_real : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_complex : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy_holds_complex : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy, rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy_holds_real : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy, rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy_holds_real_integer_exponents : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy, rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate_holds_real_integer_exponents
