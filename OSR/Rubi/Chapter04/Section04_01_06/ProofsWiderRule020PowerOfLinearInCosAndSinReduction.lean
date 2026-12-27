module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction with
    id := "integration.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

private def rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1 : CalculusRule where
  id := "integration.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "n") (.int 2))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)]
  priority := 12816
  description := "RUBI 4.1.6 #14"
  provenance := OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.provenance

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1.conditions
      rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1.body rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1.result
      rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, -, -, hn3, -, hn4⟩ := hcs
  have hn5 := hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

private theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_real : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real :=
  rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

private theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .complex :=
  rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests, OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests, OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "d" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.conditions := by
  norm_num [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests, rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.cos_zero, Complex.sin_zero, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "d" then 0 else 1
    AllConditionsHold .real .real env rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.conditions := by
  norm_num [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionWithFewerSelectionTests, rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.cos_zero, Real.sin_zero, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)

end OSR.Rubi
