module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules006To068
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRealTrigBinomialSubstitutions
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigExcluded

@[expose] public section
noncomputable section

/-! # Positive quadratic powers in real trigonometric substitutions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open RealTrigCarry

/-- The real outer order is unrestricted: the collected quadratic is positive. -/
def rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder : CalculusRule := { rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:64"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.heads := rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_holds_of_laws {E : HeadInterpretation ℝ} : rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.HoldsAwayFromExcludedPointsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  exact substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := Real.cos) (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "ff" (.args [.var "e",
      .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ =>
      ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : Real.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg Real.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    have hpos := inv_pos.mp (hq2 ▸ sq_pos_of_ne_zero hC0)
    exact EqualValuesUpToFactor.congr (by simp only [mul_one, one_mul]) ((Quotient.div hpos (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (Quotient.mul hpos (Quotient.ofInt (S.sin_even_pow_up_to_power_quotient K hq2 hS (m := "m") hm (by decide)))
        (Quotient.pow hpos
        (S.add_mul_sin_even_pow_up_to_power_quotient K rfl hq1 hq2 hS (n := "n") hn (by decide) (S.var (m := "a") (by decide)) (S.var (m := "b") (by decide))) (S.off "p" (by decide))))
        (Value.add
        (Value.add (Value.ofInt (HasIntegerValue.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) jm (by ring)))
        (Value.half (Value.mul (Value.ofInt (S.hasIntegerValue_variable (m := "n") hn (by decide))) (Value.variable _ "p"))))
        (Value.lit 1)) (by push_cast; ring)).undefinedAtZerosOf)

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.heads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.heads, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_holds_of_laws (E := E)⟩

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_instance_real :
    let r := rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "p" then 1/2 else if s = "b" then 0 else if s = "m" || s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

/-- The real outer order is unrestricted: the collected quadratic is positive. -/
def rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder : CalculusRule := { rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution with
  id := "integration.rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:68"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.heads := rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_holds_of_laws {E : HeadInterpretation ℝ} :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.x rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.conditions rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.body rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.result
      rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.integrals rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.substs := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  exact substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := Real.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : Real.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg Real.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg Real.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    have hpos := inv_pos.mp (hq2 ▸ sq_pos_of_ne_zero hC0)
    exact EqualValuesUpToFactor.congr (by simp only [mul_one, one_mul]) (Quotient.div hpos (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (Quotient.mul_left hpos (S.cos_even_pow_eq_inv_zpow K hq2 hC hm)
        (Quotient.pow hpos
        (S.add_mul_sin_even_pow_up_to_power_quotient_reversed K rfl hq1 hq2 hS (n := "n") hn (by decide) (S.var (m := "a") (by decide)) (S.var (m := "b") (by decide))) (S.off "p" (by decide))))
        (Value.add
        (Value.add (Value.ofInt (HasIntegerValue.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) jm (by ring)))
        (Value.half (Value.mul (Value.ofInt (S.hasIntegerValue_variable (m := "n") hn (by decide))) (Value.variable _ "p"))))
        (Value.lit 1)) (by push_cast; ring))

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.heads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder.heads, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_holds_of_laws (E := E)⟩

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder_instance_real :
    let r := rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "p" then 1/2 else if s = "b" then 0 else if s = "m" || s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitutionAtRealOuterOrder, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

end OSR.Rubi
