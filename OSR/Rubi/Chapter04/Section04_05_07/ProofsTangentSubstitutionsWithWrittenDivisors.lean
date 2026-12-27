module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules003To029
public import OSR.Toolkit.SubstitutionRule
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

/-- #3: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule003PowerOfSecSquaredSubstitution with
    id := "integration.rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors"
    conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.x rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.body rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.var (m := "b") (by decide) (by decide)) s) (.inv K (.var (m := "f") (by decide) (by
      decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (env "b") (.tan A) (by
      field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact (S.mul_sec_sq_pow_eq_quadratic_pow K rfl hq2 hE (by decide) (by decide))


theorem rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule003PowerOfSecSquaredSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- #10: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.body
      rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.result rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors, rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨⟨hd, hc⟩, hf⟩ := hcs
  obtain ⟨hs, hp⟩ := hF
  have ht : ∀ᶠ v in 𝓝 t, I.tanDefined (e + f * v) := hs.mono fun v => A.sec_defined_iff_tan.1
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, I.tanDefined (e + f * v) →
      a + b + 2 * b * c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 +
        b * c ^ 4 * (I.tan (e + f * v) * c⁻¹) ^ 4 = a + b * I.fn .sec (e + f * v) ^ 4 := by
    intro v hv
    rw [show I.fn .sec (e + f * v) ^ 4 = (I.fn .sec (e + f * v) ^ 2) ^ 2 by ring,
      ← A.one_add_tan_sq hv]
    field_simp
    ring
  have h3 := A.one_add_tan_sq_ne_zero ht.self_of_nhds
  refine ⟨⟨ht, hd, .inl hc⟩, (T.hasStrictDerivAt_tan_linear A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ?_⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht, hp] with v h4 h5
    rwa [h2 v h4]
  · filter_upwards [ht] with v h4
    rw [h1]
    exact .inl (A.one_add_tan_sq_ne_zero h4)
  · rw [h1, h2 t ht.self_of_nhds]
    field_simp


theorem rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ => rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ => rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩


end

/-- #11: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule011PowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl
      hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (by ring))))
      (S.var (by decide)) (by decide))) (by simp))


theorem rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule011PowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- #22: remove the selector tests not used in the substitution. -/
def rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors"
    conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.x rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.conditions rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.body rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.result
      rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.integrals rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.app2 _ (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))
      (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (by ring)))) (S.var (by decide))
      (by decide)))) (by simp))


theorem rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩


theorem rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors.heads], fun E _ =>
    rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitutionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


end OSR.Rubi
