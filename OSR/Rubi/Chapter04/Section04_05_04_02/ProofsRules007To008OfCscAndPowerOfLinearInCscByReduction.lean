module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_2_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "c")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int (2)) (.var "n")) (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.app2 .mul (.int (-1)) (.pow (.int (2)) (.int (-1)))) (.var "m"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 4535
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_2_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "A")) (.var "b")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.gt (.int (-1)) (.var "m"), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "B", "C", "a", "b", "e", "f", "m"]
  priority := 4656
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionCopy : CalculusRule where
  id := "integration.release4173_4_5_4_2_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "A") (.var "C"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "A")) (.var "b")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.gt (.int (-1)) (.var "m"), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0))]
  independent := ["A", "C", "a", "b", "e", "f", "m"]
  priority := 4657
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

/-- `rubi4542r7` with the condition `f ≠ 0`. -/
def rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction with
    id := rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #7: raising `m` by 1. -/
theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
        rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result
      rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4542r8` with the condition `f ≠ 0`. -/
def rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
    id := rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #8: raising `m` by 1. -/
theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
        rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result
      rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, he1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule007CscTimesPowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_02Rule008CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real.off_all_cuts_real
