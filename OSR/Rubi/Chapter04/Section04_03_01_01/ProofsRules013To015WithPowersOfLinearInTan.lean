module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_01Rule013PowerOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13057
  description := "RUBI 4.3.1.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:11" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#11"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.body (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10

  have guard0 := hcs (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions[0]!) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions[1]!) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by nextBound guard1
  have guard2 := hcs (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions[2]!) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power0_1 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^(n + (1)) = (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^n * (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) n 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^n = W0
  have hc : Real.cos (env "c" + (env "d" * t)) ≠ 0 := by assumption
  have secant : (Real.cos (env "c" + (env "d" * t)) ^ 2)⁻¹ = 1 + (Real.tan (env "c" + (env "d" * t)))^2 := by
    rw [← one_div]
    apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
    exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
  simp only [secant]
  generalize Real.tan (env "c" + (env "d" * t)) = Y at *
  field_simp [*]
  grobner

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_01_01Rule014OneOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule014OneOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule014OneOverLinearInTanReduction.conditions rubi04_03_01_01Rule014OneOverLinearInTanReduction.body rubi04_03_01_01Rule014OneOverLinearInTanReduction.result rubi04_03_01_01Rule014OneOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi04_03_01_01Rule014OneOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_01_01Rule014OneOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule014OneOverLinearInTanReduction.conditions rubi04_03_01_01Rule014OneOverLinearInTanReduction.body rubi04_03_01_01Rule014OneOverLinearInTanReduction.result rubi04_03_01_01Rule014OneOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> tauto
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy
  _root_.OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_01Rule008PowerOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.1 #11: raising `n` by 1. -/
theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.body
      rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.x rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.conditions rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.body rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.result
      rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.integrals rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.var (m := "b") (by decide) (by decide)) (.inv K (.var (m
      := "d") (by decide) (by decide)) h0d))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact MonomialQuotientValue.congr (.div_factor_right (.of_equalValues (.pow (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm))) (S.var (by decide)) (by decide))) (.pow K (.add_square_var K hy (S.square (m := "b")
      K (by decide)) q1) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution .real :=
  rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction_holds_complex : rubi04_03_01_01Rule013PowerOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction_holds_real : rubi04_03_01_01Rule013PowerOfLinearInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule013PowerOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents
