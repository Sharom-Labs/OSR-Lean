module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules011To042
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_09.ProofsRatioSubstitutionsWithRealRatioPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The corrected tangent or cotangent substitution for arbitrary real trinomial order. -/
def rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder : CalculusRule := { rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate with
  id := "integration.rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:49"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .or (.int (.var "m")) (.gt (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0))] }

noncomputable def rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.heads : List HeadSemantics := []

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.x rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.conditions rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.body rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.result
      rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.integrals rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.substs := by
  dsimp only
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  let G := Toolkit.PowerAlgebraLaws.real_with_heads E
  let Z := PositiveFactor.realWithHeads E
  exact substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .cot) (G :=
      (FieldInterpretation.real.withHeadInterpretation E).fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hsin, hsin, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])), ((PowerExtension.realWithHeads E).pow (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * ((FieldInterpretation.real.withHeadInterpretation E).fn .cot)
      u) (((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u) (by field_simp)
    have hT : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u := congrArg (((FieldInterpretation.real.withHeadInterpretation E).fn .cot)) hφ
    have fx : Function.update env "x" ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := (PowerExtension.realWithHeads E)) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg ((FieldInterpretation.real.withHeadInterpretation E).fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', ht])
    have vsin : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact carry_real_trinomial_through_positive_square (k := 2 * jn)
      (MonomialQuotientValue.congr (PositiveFactor.mono Z K G hz S hT (by decide) hb) (by ring) (by ring) (by ring) (by ring))
      (MonomialQuotientValue.congr (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.mul_power_right (m := "n") K
      vsin hn (.of_equalValues (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n2") K
      vsin hn2 (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring))
      (.add_square S K ⟨trivial, Int.cast_one⟩ q1) ((S.off "n" (by decide)).trans hn) (S.off "p" (by decide))

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.heads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder.heads], fun E _ =>
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_holds_of_laws E⟩

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder_instance_real :
    let r := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  norm_num [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithRealTrinomialOrder, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs.ne', hc.ne', Real.tan_eq_sin_div_cos,
    Real.cot_eq_cos_div_sin, div_pos hs hc, div_pos hc hs, hs, hc, Real.rpow_zero]

/-- The corrected tangent or cotangent substitution for arbitrary real trinomial order. -/
def rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder : CalculusRule := { rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate with
  id := "integration.rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:50"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .or (.int (.var "m")) (.gt (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0))] }

noncomputable def rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.heads : List HeadSemantics := []

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.x rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.conditions rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.body rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.result
      rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.integrals rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.substs := by
  dsimp only
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  let G := Toolkit.PowerAlgebraLaws.real_with_heads E
  let Z := PositiveFactor.realWithHeads E
  exact substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      (FieldInterpretation.real.withHeadInterpretation E).tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, hcos, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])), ((PowerExtension.realWithHeads E).pow (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (FieldInterpretation.real.withHeadInterpretation E).tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).tan u)
      ((FieldInterpretation.real.withHeadInterpretation E).tan u) (by field_simp)
    have hT : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (FieldInterpretation.real.withHeadInterpretation E).tan u := congrArg ((FieldInterpretation.real.withHeadInterpretation E).tan) hφ
    have fx : Function.update env "x" ((evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (FieldInterpretation.real.withHeadInterpretation E).tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := (PowerExtension.realWithHeads E)) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).tan hφ).trans (by simp [MonomialBases.monomial,
      hc', ht])
    have vcos : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg (FieldInterpretation.real.withHeadInterpretation E).cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact carry_real_trinomial_through_positive_square (k := 2 * jn)
      (MonomialQuotientValue.congr (PositiveFactor.mono Z K G hz S hT (by decide) hb) (by ring) (by ring) (by ring) (by ring))
      (MonomialQuotientValue.congr (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.mul_power_right (m := "n") K
      vcos hn (.of_equalValues (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n2") K
      vcos hn2 (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring))
      (.add_square S K ⟨trivial, Int.cast_one⟩ q1) ((S.off "n" (by decide)).trans hn) (S.off "p" (by decide))

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.heads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder.heads], fun E _ =>
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_holds_of_laws E⟩

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder_instance_real :
    let r := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  norm_num [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithRealTrinomialOrder, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs.ne', hc.ne', Real.tan_eq_sin_div_cos,
    Real.cot_eq_cos_div_sin, div_pos hs hc, div_pos hc hs, hs, hc, Real.rpow_zero]

end OSR.Rubi
