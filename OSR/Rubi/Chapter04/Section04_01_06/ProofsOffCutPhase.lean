module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter04.Section04_01_06.StatedOffCutPhase
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.Phase
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.TrigonometricRadicands

@[expose] public section

/-! # Rubi section 4.1.6: one cosine with a phase, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.body F' [((.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.result rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  replace hc := hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨D0, σ0, e0⟩ := hc
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hw : a * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ + I.root (b ^ 2 + c ^ 2) 2 * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ *
      I.cos (d + e * x + -1 * I.ext.head ⟨"rubi1", "Atan2"⟩ [b, c]) =
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ := by
    rw [neg_one_mul]
    linear_combination (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ * A.cos_sub b c (d + e * x) h0
  rw [hw]
  have Y0 := L.pow.ne_zero _ _ hz
  have hY := L.root_of_half _ _ 1 hz (by norm_num)
  have Y1 := L.root_ne_zero hY Y0
  have W0 := left_ne_zero_of_mul Y0
  exact ⟨⟨⟨σ0, ⟨hr, σ0⟩, hd⟩, hY⟩, ⟨⟨W0, hF⟩, ⟨W0, σ0⟩, hY⟩, by ring, inv_mul_cancel_right₀ Y1 _⟩

theorem rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex [OSR.Heads.atan2]) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.body rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hF
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseAngleLaws.complex hE).dom _ _ hd
  have hxy : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact h0 (by rw [h.1, h.2]; ring)
  have hρ : (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 := L.root_ne_zero hr h0
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hxy (show env "e" ≠ 0 by tauto)).const_mul (inv_ne_zero (show env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 by tauto))).congr fun v => by slope_values [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts]; ring⟩

theorem rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts .complex := by
  refine ⟨atan2_allHeadsHaveMeaning_complex, fun E hE => ⟨rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  exact rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (PhaseAngleLaws.complex hE) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ [] _ (by simp [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts]))

open OSR.Calculus in
/-- `rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.withConstantsOffCut with id := "integration.rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut" }

/-- The heads of `rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut`. -/
noncomputable def rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads

theorem rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads] <;> decide) rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts .real := by
  refine ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (PhaseAngleLaws.real hE) (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hN _ z hz => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hF := hN.self_of_nhds
  obtain rfl := List.mem_singleton.1 hz
  slope_values [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hN hF ⊢
  have A := PhaseAngleLaws.real hE
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  replace hc := hc.2
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hρ : (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 ^ 2 = env "b" ^ 2 + env "c" ^ 2 := L.root_sq _ hr
  have hρ0 : 0 ≤ (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 := by
    rw [show (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 = √(env "b" ^ 2 + env "c" ^ 2) from real_root_two _]
    exact Real.sqrt_nonneg _
  have hw := fun v => A.cos_sub (env "b") (env "c") (env "d" + env "e" * v) h0
  have W1 := (TrigLawsNearPoint.realWithHeads E).cos_factor_ne_zero (a := env "a") (b := (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2)
    (c := env "d" + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"]) (d := env "e") (t := x)
    (hN.mono fun v hv => by
      rw [show env "d" + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] + env "e" * v =
        env "d" + env "e" * v + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] by ring, hw v, ← add_assoc]
      exact hv) (by rw [hρ]; intro h; exact hc.1 (by linear_combination h)) (.inl (by tauto))
  rw [show env "d" + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] + env "e" * x =
        env "d" + env "e" * x + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] by ring, hw x, ← add_assoc] at W1
  have W2 := lt_of_le_of_ne ((real_root_defined_two _).1 hF) (Ne.symm W1)
  have h1 := Real.cos_le_one (env "d" + env "e" * x + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"])
  have h2 := hw x
  change _ * Real.cos _ = _ at h2
  exact .inl (mul_pos W2 (inv_pos.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hρ0])))

theorem rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.body F' [((.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.result rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  replace hc := hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨σ0, e0⟩ := hc
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hw : a * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ + I.root (b ^ 2 + c ^ 2) 2 * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ *
      I.cos (d + e * x + -1 * I.ext.head ⟨"rubi1", "Atan2"⟩ [b, c]) =
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ := by
    rw [neg_one_mul]
    linear_combination (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ * A.cos_sub b c (d + e * x) h0
  rw [hw]
  have Y0 := L.pow.ne_zero _ _ hz
  have hY := L.root_of_half _ _ 1 hz (by norm_num)
  have Y1 := L.root_ne_zero hY Y0
  have W0 := left_ne_zero_of_mul Y0
  refine ⟨⟨⟨⟨σ0, ⟨hr, σ0⟩, hd⟩, hY⟩, Y1⟩, ⟨⟨⟨W0, σ0⟩, hY⟩, W0, hF.1⟩, by ring, ?_⟩
  have W1 := hF.2
  generalize I.root (_ * _) 2 = Y at *
  field_simp

theorem rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex [OSR.Heads.atan2]) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.body rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hF
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseAngleLaws.complex hE).dom _ _ hd
  have hxy : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact h0 (by rw [h.1, h.2]; ring)
  have hρ : (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 := L.root_ne_zero hr h0
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hxy (show env "e" ≠ 0 by tauto)).const_mul (inv_ne_zero (show env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 by tauto))).congr fun v => by slope_values [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts]; ring⟩

theorem rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts .complex := by
  refine ⟨atan2_allHeadsHaveMeaning_complex, fun E hE => ⟨rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  exact rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (PhaseAngleLaws.complex hE) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ [] _ (by simp [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts]))

open OSR.Calculus in
/-- `rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.withConstantsOffCut with id := "integration.rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut" }

/-- The heads of `rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut`. -/
noncomputable def rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads

theorem rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads] <;> decide) rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts .real := by
  refine ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (PhaseAngleLaws.real hE) (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hN _ z hz => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hF := hN.self_of_nhds
  obtain rfl := List.mem_singleton.1 hz
  slope_values [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hN hF ⊢
  have A := PhaseAngleLaws.real hE
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  replace hc := hc.2
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hρ : (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 ^ 2 = env "b" ^ 2 + env "c" ^ 2 := L.root_sq _ hr
  have hρ0 : 0 ≤ (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 := by
    rw [show (FieldInterpretation.real.withHeadInterpretation E).root (env "b" ^ 2 + env "c" ^ 2) 2 = √(env "b" ^ 2 + env "c" ^ 2) from real_root_two _]
    exact Real.sqrt_nonneg _
  have hw := fun v => A.cos_sub (env "b") (env "c") (env "d" + env "e" * v) h0
  have W2 := lt_of_le_of_ne ((real_root_defined_two _).1 hF.1) (fun h => hF.2 (by rw [← h]; exact (real_root_two 0).trans Real.sqrt_zero))
  have h1 := Real.cos_le_one (env "d" + env "e" * x + -(FieldInterpretation.real.withHeadInterpretation E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"])
  have h2 := hw x
  change _ * Real.cos _ = _ at h2
  exact .inl (mul_pos W2 (inv_pos.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hρ0])))

end OSR.Rubi
