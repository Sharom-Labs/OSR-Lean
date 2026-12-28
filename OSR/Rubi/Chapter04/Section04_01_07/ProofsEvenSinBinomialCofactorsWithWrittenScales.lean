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
def rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule046PowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:60"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _ h =>
      A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.undefinedAtZerosOf (.pow K (S.add_mul_sin_even_pow_up_to_power_quotient_reversed K rfl hq1 hq2 hS hn (by decide) (S.var (by decide)) (S.var (by
      decide))) hp (S.off "p" (by decide)))) (.add (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (jn * jp) (by ring)) (.lit 1)) (by ring))

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule046PowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "n" then 2 else 1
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
  norm_num [rubi04_01_07Rule046PowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule046PowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:64"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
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
      (.undefinedAtZerosOf (.mul hq1 (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (.pow K (S.add_mul_sin_even_pow_up_to_power_quotient K rfl hq1 hq2 hS hn
      (by decide) (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add
      (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.half K (.mul (S.hasIntegerValue_variable (m :=
      "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by
      ring))

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" || s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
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
  norm_num [rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:68"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.x rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.conditions rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.body rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.result
      rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.integrals rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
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
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (S.add_mul_sin_even_pow_up_to_power_quotient_reversed K rfl hq1 hq2 hS hn (by decide)
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" || s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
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
  norm_num [rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales : CalculusRule := { rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected with
  id := "integration.rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:73"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.heads := rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.x rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.conditions rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.body rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.result
      rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.integrals rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.tan u, hδ,
      one_ne_zero, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ =>
      ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fd : evalWithPowers I P (Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * I.tan u)) (.fn "ff" (.args [.var "e", .var "f"])) = N.monomial 1 0 0 0 := (s _ (.update
      _)).2.trans (by simp [MonomialBases.monomial, ha])
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (.of_equalValues (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide))) (.pow (l := "p") K (.add_rev (.div_factor_right (.of_equalValues (S.var (by decide)))
      (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (jn) (by ring)))) (.div_factor_right (.div_factor_right (.mul_power_right (m := "n") K vsin hn (.of_equalValues
      (S.var (by decide)))) (.pow K ⟨(s _ (.update _)).1, fd⟩ (S.hasIntegerValue_variable (m := "n") hn (by decide))))
      (.pow K (.var fx) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by
      ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩
      q1) (.add (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by
      decide))) (jn * jp) (by ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.heads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.heads, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.heads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales.heads, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-! Substitutions with a free factor `ff[e, f]` -/


theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "n" then 2 else 1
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
  norm_num [rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrectedWithWrittenScales, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

end OSR.Rubi
