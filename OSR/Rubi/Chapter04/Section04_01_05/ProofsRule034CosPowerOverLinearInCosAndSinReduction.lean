module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13029
  description := "RUBI 4.1.5 #34"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:34" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#34"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + 2) : ℝ) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : m < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (Real.cos (env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by grind -ring
  have power0_1 : (Real.cos (env "c" + (env "d" * t)))^(m + (1)) = (Real.cos (env "c" + (env "d" * t)))^m * (Real.cos (env "c" + (env "d" * t)))^1 := by
    exact (congrArg (fun exponent : ℤ => (Real.cos (env "c" + (env "d" * t)))^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (zpow_add_int (Real.cos (env "c" + (env "d" * t))) m 1 dom0)
  have power0_2 : (Real.cos (env "c" + (env "d" * t)))^(m + (2)) = (Real.cos (env "c" + (env "d" * t)))^m * (Real.cos (env "c" + (env "d" * t)))^2 := by
    exact (congrArg (fun exponent : ℤ => (Real.cos (env "c" + (env "d" * t)))^exponent)
      (show (m + (2)) = m+(2:ℕ) by omega)).trans (zpow_add_int (Real.cos (env "c" + (env "d" * t))) m 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (Real.cos (env "c" + (env "d" * t)))^m = W0
  have circle := Real.sin_sq_add_cos_sq (env "c" + (env "d" * t))
  generalize Real.sin (env "c" + (env "d" * t)) = S at *
  generalize Real.cos (env "c" + (env "d" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #34: splitting into two integrals. -/
theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.conditions
      rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.body rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.result
      rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (c + d * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W1 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W2 at *
  generalize P.pow (I.cos (c + d * t)) m = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_complex : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy_holds_complex : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy_holds_real : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy_holds_real_integer_exponents : rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy, rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule034CosPowerOverLinearInCosAndSinReductionListCopyNondegenerate_holds_real_integer_exponents
