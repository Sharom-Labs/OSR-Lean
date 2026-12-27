module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules017To071AndUnreleasedRules033To065
public import OSR.Toolkit.SubstitutionRule
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.TrigExcluded
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.conditions rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.body
      rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.result rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.integrals rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "e" = e, env "f" = f at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨hf, hd, hc⟩ := hcs
  obtain ⟨ht, hu⟩ := hF
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, c * (I.tan (e + f * v) * c⁻¹) = I.tan (e + f * v) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne_zero ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, (T.hasStrictDerivAt_tan_linear A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ht.mono fun v h => .inl (A.one_add_tan_sq_ne_zero h)⟩, hd, hu⟩, ?_, hd, .inl hf⟩
  field_simp

theorem rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.conditions rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.body
      rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.result rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.integrals rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨-(I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹),
      -(env "f" * (1 + I.fn .cot (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "e" = e, env "f" = f at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨hf, hd, hc⟩ := hcs
  obtain ⟨ht, hu⟩ := hF
  have h1 : ∀ v, 1 + c ^ 2 * (I.fn .cot (e + f * v) * c⁻¹) ^ 2 = 1 + I.fn .cot (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, c * (I.fn .cot (e + f * v) * c⁻¹) = I.fn .cot (e + f * v) := fun v => by field_simp
  have h3 := A.one_add_cot_sq_ne_zero ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ?_, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ht.mono fun v h => .inl (A.one_add_cot_sq_ne_zero h)⟩, hd, hu⟩, ?_, hd, .inl hf⟩
  · simpa using (T.hasStrictDerivAt_cot_linear A ht.self_of_nhds).mul_const c⁻¹
  · field_simp

theorem rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

end

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.sin A) A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.x rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.conditions rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.body rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.result
      rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.integrals rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by field_simp)⟩

theorem rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

/-- RUBI 4.7.5 #66, off the branch cut of c tan((v0 + v1 x)/2) -/
def rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts : CalculusRule := { rubi04_07_05Rule071FunctionTimesSinPowerRewriting with
  id := "integration.rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .tan (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1))))))]
  description := "RUBI 4.7.5 #66, off the branch cut of c tan((v0 + v1 x)/2)" }

/-- The heads `rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.body F' [((.app2 .mul (.var "c") (.app1 .tan (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1)))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.result rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts] at *
  slope_values [rubi04_07_05Rule071FunctionTimesSinPowerRewriting] at hc hF hz ⊢
  generalize env "c" = c, env "m" = m, env "v0" = v0, env "v1" = v1 at *
  generalize hh : (v0 + v1 * x) * 2⁻¹ = h at *
  have e2 : v0 + v1 * x = 2 * h := by rw [← hh]; ring
  rw [e2] at hF ⊢
  obtain ⟨⟨j, hj⟩, w0, c0, m0⟩ := hc
  obtain ⟨hu, hS⟩ := hF
  have S0 := L.pow.ne_zero _ _ hS
  have T0 := L.pow.ne_zero _ _ hz
  have q := L.fn.sq h
  have k := L.fn.sin_two h
  have s0 : I.sin h ≠ 0 := fun h0 => S0 (by rw [k, h0]; ring)
  have cs0 : I.cos h ≠ 0 := fun h0 => S0 (by rw [k, h0]; ring)
  have k2 := L.fn.cos_two h
  have t1 := L.fn.tan_eq h
  have i1 : P.powDefined (I.sin h) (2 * m) := by
    have := L.pow.int_defined (I.sin h) (2 * j - 1) s0
    rwa [show ((2 * j - 1 : ℤ) : 𝕜) = 2 * m by push_cast; linear_combination (-2) * hj] at this
  have ht : I.tanDefined h := L.fn.tan_of _ cs0
  have T1 : I.tan h ≠ 0 := right_ne_zero_of_mul T0
  have tanSq : 1 + I.tan h ^ 2 = (I.cos h ^ 2)⁻¹ := by
    rw [t1]
    field_simp
    linear_combination q
  refine ⟨⟨⟨hu, i1⟩, ⟨ht, hz⟩, L.pow_ne hz⟩,
    ⟨⟨⟨⟨c0, right_ne_zero_of_mul S0⟩, hS⟩, ⟨⟨c0, ht, T1, FunctionHasDerivativeAt.tan L.fn ht rfl⟩, hz⟩⟩, s0, i1⟩, ?_, ?_⟩
  · rw [tanSq, k, k2, t1]
    field_simp
    linear_combination -2 * m * v1 * q
  · field_simp [L.pow_ne hz, L.pow_ne i1]

/-- Instance: `c = v1 = 1`, `v0 = 0`, `m = 1/2`, and `u` identically one, near `x = π/2`. -/
theorem rubi04_07_05Rule071FunctionTimesSinPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule071FunctionTimesSinPowerRewriting.heads rubi04_07_05Rule071FunctionTimesSinPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule071FunctionTimesSinPowerRewriting.heads], fun E _ => rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF _ => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts] at *
  slope_values [rubi04_07_05Rule071FunctionTimesSinPowerRewriting] at hc hx ⊢
  generalize env "c" = c, env "m" = m, env "v0" = v0, env "v1" = v1 at *
  have e1 : v0 + v1 * x = 2 * ((v0 + v1 * x) * 2⁻¹) := by ring
  let θ := (v0 + v1 * x) * 2⁻¹
  have k := L.fn.sin_two θ
  have c0 : (FieldInterpretation.real.withHeadInterpretation E).cos θ ≠ 0 := fun h => by
    have hzero : (FieldInterpretation.real.withHeadInterpretation E).sin (v0 + v1 * x) = 0 := by
      rw [e1, ← show θ = (v0 + v1 * x) * 2⁻¹ from rfl, k, h]; ring
    exact L.pow.ne_zero _ _ hx.2 (by rw [hzero, mul_zero])
  change (PowerExtension.realWithHeads E).powDefined (c * (FieldInterpretation.real.withHeadInterpretation E).tan θ) m
  rw [L.fn.tan_eq]
  have eq : c * ((FieldInterpretation.real.withHeadInterpretation E).sin θ * ((FieldInterpretation.real.withHeadInterpretation E).cos θ)⁻¹) =
      (2 * (FieldInterpretation.real.withHeadInterpretation E).cos θ ^ 2)⁻¹ * (c * (FieldInterpretation.real.withHeadInterpretation E).sin (v0 + v1 * x)) := by
    conv_rhs => rw [e1, ← show θ = (v0 + v1 * x) * 2⁻¹ from rfl, k]
    field_simp
  rw [eq]
  refine powDefined_pos_mul_real _ _ _ ?_ hx.2
  change 0 < (2 * (FieldInterpretation.real.withHeadInterpretation E).cos θ ^ 2)⁻¹
  positivity

theorem rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  simp only [rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts] at *
  slope_values [rubi04_07_05Rule071FunctionTimesSinPowerRewriting] at hc
  simp only [rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have v0 : env "v1" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  have c0 : env "c" ≠ 0 := by tauto
  have hd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).tanDefined (env "v0" * 2⁻¹ + env "v1" * 2⁻¹ * v) :=
    hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule071FunctionTimesSinPowerRewriting] at hv
      refine L.fn.tan_of _ fun h => L.pow.ne_zero _ _ hv.2 ?_
      rw [show env "v0" + env "v1" * v = 2 * (env "v0" * 2⁻¹ + env "v1" * 2⁻¹ * v) by ring, L.fn.sin_two, h, mul_zero, mul_zero]
  have e1 : ∀ v, (env "v0" + env "v1" * v) * 2⁻¹ = env "v0" * 2⁻¹ + env "v1" * 2⁻¹ * v := fun v => by ring
  exact ⟨hd.mono fun v hv => by slope_values [rubi04_07_05Rule071FunctionTimesSinPowerRewriting]; rwa [e1],
    ((hasNonzeroDerivativeNear_tangent v0 hd).const_mul c0).congr fun v => by slope_values [rubi04_07_05Rule071FunctionTimesSinPowerRewriting]; rw [e1]⟩

/-- Instance: `c = v1 = 1`, `v0 = 0`, `m = 1/2`, and `u` identically one, near `x = π/2`. -/
theorem rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ [] _ (by simp [rubi04_07_05Rule071FunctionTimesSinPowerRewritingAwayFromBranchCuts]))

end

end OSR.Rubi
