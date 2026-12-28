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
def rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution with
  id := "integration.rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:56"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.heads := rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.x rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.conditions rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.body rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.result
      rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.integrals rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (2 * jm + 1)) (.sin A) (by field_simp) (fun _ h => h) fun v hF => ?_⟩
    have hc0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hR : evalWithPowers I P _ (.app1 .tan _) = _ := (A.tan_eq _).trans (congrArg (fun u => I.sin u *
      (I.cos u)⁻¹) hφ)
    have hq := (HasCofactorDerivative.sin A).sq (env "e" + env "f" * v)
    exact (S.ratio_odd_pow_mul_up_to_factor K hq hR hc0 hm (by decide) (.pow (.app2 _ (S.var (by decide)) (.pow
      (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))) (S.var (by decide)) (by
      decide)))

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.heads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.heads, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads], fun E _ =>
    rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.heads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales.heads, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads], fun E _ =>
    rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun _ => 1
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
  norm_num [rubi04_01_07Rule038TanPowerTimesSinPowerSubstitutionWithWrittenScales, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:66"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.x rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.conditions rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.body rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.result
      rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.integrals rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative 1 (.sin A) (by field_simp) (fun _ h => h) fun v
      hF => ?_⟩
    have hc0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hq := (HasCofactorDerivative.sin A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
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
  norm_num [rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

/-- The written chart uses only the phase scale and its power identities. -/
def rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales : CalculusRule := { rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:70"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads := rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.x rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.conditions rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.body rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.result
      rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.integrals rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (2 * jm + 1)) (.sin A) (by field_simp) (fun _ h => h) fun v hF => ?_⟩
    have hc0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hR : evalWithPowers I P _ (.app1 .tan _) = _ := (A.tan_eq _).trans (congrArg (fun u => I.sin u *
      (I.cos u)⁻¹) hφ)
    have hq := (HasCofactorDerivative.sin A).sq (env "e" + env "f" * v)
    exact (S.ratio_odd_pow_mul_up_to_factor K hq hR hc0 hm (by decide) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales.heads, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_real :
    let r := rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales_instance_complex :
    let r := rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales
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
  norm_num [rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitutionWithWrittenScales, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, htc,
    Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc, Complex.slitPlane_ne_zero htc,
    show (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = 1 by rw [Complex.cpow_neg_one]; norm_num]

end OSR.Rubi
