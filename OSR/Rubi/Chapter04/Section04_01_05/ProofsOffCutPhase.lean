module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter04.Section04_01_05.StatedOffCutPhase
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.Phase
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.1.5: one cosine with a phase, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (A : PhaseAngleLaws I ⟨"rubi1", "Atan2"⟩)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.body F' [((.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)) (.int (-1)))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.result rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "a", env "b"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  replace hc := hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have r0 := L.root_ne_zero hr h0
  have hw : I.cos (c + d * x + -1 * I.ext.head ⟨"rubi1", "Atan2"⟩ [a, b]) =
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) * (I.root (a ^ 2 + b ^ 2) 2)⁻¹ := by
    rw [neg_one_mul, ← A.cos_sub a b (c + d * x) h0]
    field_simp
  rw [hw]
  have W0 := L.pow.ne_zero _ _ hF
  exact ⟨⟨hd, hz⟩, ⟨⟨W0, hF⟩, ⟨W0, h0, hr⟩, hz⟩, by ring, inv_mul_cancel_right₀ (L.alg.ne_zero _ _ hz) _⟩

theorem rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex [OSR.Heads.atan2]) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.conditions rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.body rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hF
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "a", env "b"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseAngleLaws.complex hE).dom _ _ hd
  have hxy : env "a" ≠ 0 ∨ env "b" ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact h0 (by rw [h.1, h.2]; ring)
  have hρ : (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + env "b" ^ 2) 2 ≠ 0 := L.root_ne_zero hr h0
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := 0) (d := env "c") hxy (show env "d" ≠ 0 by tauto)).const_mul (inv_ne_zero (show (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + env "b" ^ 2) 2 ≠ 0 by tauto))).congr fun v => by slope_values [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts]; ring⟩

theorem rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts .complex := by
  refine ⟨atan2_allHeadsHaveMeaning_complex, fun E hE => ⟨rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  exact rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (PhaseAngleLaws.complex hE) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ [] _ (by simp [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts]))

open OSR.Calculus in
/-- `rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.withConstantsOffCut with id := "integration.rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut" }

/-- The heads of `rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut`. -/
noncomputable def rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads

theorem rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCutsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads] <;> decide) rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts.heads rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts .real := by
  refine ⟨atan2_allHeadsHaveMeaning_real, fun E hE => rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (PhaseAngleLaws.real hE) (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hN _ z hz => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hF := hN.self_of_nhds
  obtain rfl := List.mem_singleton.1 hz
  slope_values [rubi04_01_05Rule008PowerOfLinearInCosAndSinRewritingAwayFromBranchCuts] at hc hN hF ⊢
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "a", env "b"] := by
    have := hc.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseAngleLaws.real hE).dom _ _ hd
  have hρ : 0 < (FieldInterpretation.real.withHeadInterpretation E).root (env "a" ^ 2 + env "b" ^ 2) 2 := by
    rw [show (FieldInterpretation.real.withHeadInterpretation E).root (env "a" ^ 2 + env "b" ^ 2) 2 = √(env "a" ^ 2 + env "b" ^ 2) from real_root_two _]
    exact Real.sqrt_pos.2 (lt_of_le_of_ne ((real_root_defined_two _).1 hr) (Ne.symm h0))
  rcases hF with h | ⟨h, k, hk⟩
  · exact .inl (mul_pos h (inv_pos.2 hρ))
  · exact .inr ⟨mul_ne_zero h (inv_ne_zero hρ.ne'), k, hk⟩

end OSR.Rubi
