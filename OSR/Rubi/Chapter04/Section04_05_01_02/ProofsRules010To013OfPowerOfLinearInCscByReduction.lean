module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4512r10` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #10: raising `m` by 1. -/
theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hi1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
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
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4512r11` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #11: raising `m` by 1. -/
theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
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
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4512r13` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #13: raising `m` by 1. -/
theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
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
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real
