module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule046CscOverLinearInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13762
  description := "RUBI 4.5.1.2 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:45" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#45"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.conditions rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body
    rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.result rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        1 + env "a" * (env "b")⁻¹ * Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h
    obtain ⟨hsw, hne⟩ := h
    refine ⟨hsw, ?_⟩
    intro h0
    apply hne
    field_simp
    field_simp at h0
    linear_combination h0
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb] using (hD w hw).2
  · filter_upwards with w
    simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((1 + env "a" * (env "b")⁻¹ * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body =
        (Real.sin (env "e" + env "f" * t))⁻¹ *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    have hq1 : env "b" + env "a" * S ≠ 0 := by
      intro h0; apply hq0; field_simp; linear_combination h0
    rw [show 1 + env "a" * (env "b")⁻¹ * S = (env "b" + env "a" * S) / env "b" by
      field_simp]
    rw [show env "a" + env "b" * S⁻¹ = (env "b" + env "a" * S) / S by field_simp; ring]
    generalize hE : env "b" + env "a" * S = D at hq1 ⊢
    field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4512r44` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #44: lowering `m` by 2. -/
theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4512r47` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #47: raising `m` by 1. -/
theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.body rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.result rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H2 hn3 (L.fn.csc_ne _ H5)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨H6, ⟨H6, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨H6, H6⟩, ⟨H6, H7⟩, (L.root_ne_zero H7 hn5)⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  have hs1 := L.root_sq _ H7
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_real : rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.body (rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion,rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion,rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g0 g1 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g0 g1 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule046CscOverLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_02Rule046CscOverLinearInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule046CscOverLinearInCscRewriting, rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate]) (by simp)
    rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real
