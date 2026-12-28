module

public import Mathlib.Data.String.Basic
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules011To042
public import OSR.Toolkit.PositiveFactor
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The corrected tangent or cotangent substitution with its scale and power restrictions. -/
def rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale : CalculusRule := { rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate with
  id := "integration.rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:49"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .or (.int (.var "m")) (.gt (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0))] }

noncomputable def rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.heads : List HeadSemantics := []

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (G : PowerAlgebraLaws I P) (Z : PositiveFactor I P) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.x rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.conditions rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.body rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.result
      rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.integrals rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hsin, hsin, evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalWithPowers I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (I.fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (I.fn .cot)
      u) ((I.fn .cot) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (I.fn .cot) u := congrArg ((I.fn .cot)) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (I.fn .cot) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg (I.fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', ht])
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.mul_power_right (m := "n") K
      vsin hn (.of_equalValues (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n2") K
      vsin hn2 (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K
      ⟨trivial, Int.cast_one⟩ q1) (.add (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m :=
      "p") hp (by decide))) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.heads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.heads], fun E _ =>
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E) (PositiveFactor.realWithHeads E)⟩

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.heads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale.heads], fun E _ =>
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PositiveFactor.complexWithHeads E)⟩

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_instance_real :
    let r := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  norm_num [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs.ne', hc.ne', Real.tan_eq_sin_div_cos,
    Real.cot_eq_cos_div_sin, div_pos hs hc, div_pos hc hs, hs, hc, Real.rpow_zero]

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale_instance_complex :
    let r := rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact Complex.ofReal_mem_slitPlane.2 hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact Complex.ofReal_mem_slitPlane.2 hc
  norm_num [rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionWithWrittenScale, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, Complex.cpow_zero,
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'),
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

/-- The corrected tangent or cotangent substitution with its scale and power restrictions. -/
def rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale : CalculusRule := { rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate with
  id := "integration.rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:50"
  conditions := [.ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .or (.int (.var "m")) (.gt (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0))] }

noncomputable def rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.heads : List HeadSemantics := []

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (G : PowerAlgebraLaws I P) (Z : PositiveFactor I P) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.x rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.conditions rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.body rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.result
      rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.integrals rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalWithPowers I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), I.tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      I.tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', ht])
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.mul_power_right (m := "n") K
      vcos hn (.of_equalValues (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n2") K
      vcos hn2 (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K
      ⟨trivial, Int.cast_one⟩ q1) (.add (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m :=
      "p") hp (by decide))) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.heads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.heads], fun E _ =>
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E) (PositiveFactor.realWithHeads E)⟩

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.heads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale.heads], fun E _ =>
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PositiveFactor.complexWithHeads E)⟩

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_instance_real :
    let r := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  norm_num [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs.ne', hc.ne', Real.tan_eq_sin_div_cos,
    Real.cot_eq_cos_div_sin, div_pos hs hc, div_pos hc hs, hs, hc, Real.rpow_zero]

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale_instance_complex :
    let r := rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s ∈ (["a", "d", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact Complex.ofReal_mem_slitPlane.2 hs
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact Complex.ofReal_mem_slitPlane.2 hc
  norm_num [rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionWithWrittenScale, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate,  ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.fn,
    FieldInterpretation.fnDefined, intValue?_eq_some_iff, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc',
    Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, Complex.cpow_zero,
    div_ne_zero (Complex.slitPlane_ne_zero hs') (Complex.slitPlane_ne_zero hc'),
    div_ne_zero (Complex.slitPlane_ne_zero hc') (Complex.slitPlane_ne_zero hs'),
    show ∃ j : ℤ, (0 : ℂ) = j from ⟨0, by simp⟩]

end OSR.Rubi
