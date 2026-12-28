module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules006To068
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FreeFactor
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TanCarry
import OSR.Toolkit.TrigExcluded

import OSR.Toolkit.MonomialCarry
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section

/-! # Trigonometric substitutions without nonzero pattern selectors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:39"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "ff" (.args [.var "e",
      .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ =>
      ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.undefinedAtZerosOf (.mul hq1 (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (.pow K (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (S.hasIntegerValue_variable (m := "p") hp (by decide)))
      (.lit 1)) (by ring))

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "m" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  have htc : Complex.tan 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_tan, Complex.ofReal_mem_slitPlane]; exact ht
  norm_num [rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:43"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.x rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.conditions rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.body rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.result
      rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.integrals rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by
      decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K (S.hasIntegerValue_variable (m
      := "m") hm (by decide)) (jm) (by ring)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1)) (by
      ring))

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "m" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  have htc : Complex.tan 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_tan, Complex.ofReal_mem_slitPlane]; exact ht
  norm_num [rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:47"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.x rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.conditions rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.body rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.result
      rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.integrals rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq
      K rfl) (.mul hq1 (EqualValues.equalValuesUpToPowerQuotient (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide))) (.pow K (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.lit 1)) (by ring))

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  have htc : Complex.tan 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_tan, Complex.ofReal_mem_slitPlane]; exact ht
  norm_num [rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:52"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.x rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.conditions rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.body rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.result
      rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.integrals rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hn) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "ff" (.args
      [.var "e", .var "f"])) ^ (2 * jn : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul hq1 (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (S.sin_even_pow_up_to_power_quotient K hq2 hS hn (by decide))) (.pow K
      (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by
      decide)))) (.add (.add (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))) ((jm + jn)) (by ring)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" || s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "m" || s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  have htc : Complex.tan 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_tan, Complex.ofReal_mem_slitPlane]; exact ht
  norm_num [rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

end OSR.Rubi
