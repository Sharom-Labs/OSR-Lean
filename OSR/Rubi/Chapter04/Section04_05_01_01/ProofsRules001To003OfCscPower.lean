module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4511r3` with the condition `d ≠ 0`. -/
def rubi04_05_01_01Rule003CscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_01Rule003CscPowerReduction with
    id := rubi04_05_01_01Rule003CscPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #3: raising `n` by 2. -/
theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule003CscPowerReductionNondegenerate.conditions
      rubi04_05_01_01Rule003CscPowerReductionNondegenerate.body
        rubi04_05_01_01Rule003CscPowerReductionNondegenerate.result
      rubi04_05_01_01Rule003CscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule003CscPowerReductionNondegenerate, rubi04_05_01_01Rule003CscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hi1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.csc (c + d * t)) n
    * (b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.csc (c + d * t)) n
    * (b * I.fn UnaryOperation.csc (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  field_simp
  grind

theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_real : rubi04_05_01_01Rule003CscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_01Rule003CscPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_complex : rubi04_05_01_01Rule003CscPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi4511r2` with the condition `d ≠ 0`. -/
def rubi04_05_01_01Rule002CscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_01Rule002CscPowerReduction with
    id := rubi04_05_01_01Rule002CscPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #2: lowering `n` by 2. -/
theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule002CscPowerReductionNondegenerate.conditions
      rubi04_05_01_01Rule002CscPowerReductionNondegenerate.body
        rubi04_05_01_01Rule002CscPowerReductionNondegenerate.result
      rubi04_05_01_01Rule002CscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule002CscPowerReductionNondegenerate, rubi04_05_01_01Rule002CscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hi1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.csc (c + d * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.csc (c + d * t))
    n / (b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.csc (c + d * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.csc (c + d * t))
    n / (b * I.fn UnaryOperation.csc (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_real : rubi04_05_01_01Rule002CscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_01Rule002CscPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_complex : rubi04_05_01_01Rule002CscPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_01_01Rule001CscPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_01_01Rule001CscPowerSubstitution.x rubi04_05_01_01Rule001CscPowerSubstitution.conditions rubi04_05_01_01Rule001CscPowerSubstitution.body rubi04_05_01_01Rule001CscPowerSubstitution.result
      rubi04_05_01_01Rule001CscPowerSubstitution.integrals rubi04_05_01_01Rule001CscPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .cot) u) ((I.fn .cot) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .cot) u) "x" = (I.fn .cot) u :=
      (Function.update_self ..).trans (one_mul _)
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.monomial_pow_div_factor (m := "n") K vcsc hn (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.add (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (.mul
      (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_05_01_01Rule001CscPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_01Rule001CscPowerSubstitution .real :=
  rubi04_05_01_01Rule001CscPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_01Rule001CscPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_01Rule001CscPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule001CscPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_01Rule002CscPowerReduction_holds_complex : rubi04_05_01_01Rule002CscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_01Rule002CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule002CscPowerReduction, rubi04_05_01_01Rule002CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_01Rule002CscPowerReduction_holds_real : rubi04_05_01_01Rule002CscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_01Rule002CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule002CscPowerReduction, rubi04_05_01_01Rule002CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule002CscPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_01Rule003CscPowerReduction_holds_complex : rubi04_05_01_01Rule003CscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_01Rule003CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule003CscPowerReduction, rubi04_05_01_01Rule003CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_01Rule003CscPowerReduction_holds_real : rubi04_05_01_01Rule003CscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_01Rule003CscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule003CscPowerReduction, rubi04_05_01_01Rule003CscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule003CscPowerReductionNondegenerate_holds_real.off_all_cuts_real
