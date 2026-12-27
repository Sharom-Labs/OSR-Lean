module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.StatedOffCutMonomials
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Rubi section 4.5.11: powers of e x and x, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.body F' [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.result rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hk, j, hj⟩ := hc
  obtain ⟨h1, ⟨hx, hs⟩, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  simp only [hj, show m + -1 * (j : 𝕜) = m + ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hz, ⟨hx, hs⟩, hp⟩, ⟨⟨⟨e0, hk, L.pow.int_defined _ _ e0⟩, ⟨e0, x0⟩, hk, L.pow.shift_defined _ _ _ h1⟩, x0, hk, L.pow.shift_defined _ _ _ hz⟩, by ring, ?_⟩
  rw [L.pow.pow_add_int _ _ _ E0, L.pow.pow_add_int _ _ _ x0, L.pow.pow_int, mul_zpow, zpow_neg, zpow_neg]
  have z1 := zpow_ne_zero j e0
  have z2 := zpow_ne_zero j x0
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.fn .sec (c + d * P.pow x n)) p = Q
  field_simp

theorem rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.body rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts]; try exact hv,
    (HasNonzeroDerivativeNear.var t).congr fun v => by slope_values [rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts]⟩

theorem rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.heads rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_11Rule013XPowerTimesPowerOfLinearInSecOfBinomialRewritingAwayFromBranchCuts]))

theorem rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.body F' [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.conditions F' rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.result rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hk, j, hj⟩ := hc
  obtain ⟨h1, ⟨hx, hs⟩, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  simp only [hj, show m + -1 * (j : 𝕜) = m + ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hz, ⟨hx, hs⟩, hp⟩, ⟨⟨⟨e0, hk, L.pow.int_defined _ _ e0⟩, ⟨e0, x0⟩, hk, L.pow.shift_defined _ _ _ h1⟩, x0, hk, L.pow.shift_defined _ _ _ hz⟩, by ring, ?_⟩
  rw [L.pow.pow_add_int _ _ _ E0, L.pow.pow_add_int _ _ _ x0, L.pow.pow_int, mul_zpow, zpow_neg, zpow_neg]
  have z1 := zpow_ne_zero j e0
  have z2 := zpow_ne_zero j x0
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.fn .csc (c + d * P.pow x n)) p = Q
  field_simp

theorem rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.conditions rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.body rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts]; try exact hv,
    (HasNonzeroDerivativeNear.var t).congr fun v => by slope_values [rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts]⟩

theorem rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.heads rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts.heads]) rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_11Rule014XPowerTimesPowerOfLinearInCscOfBinomialRewritingAwayFromBranchCuts]))

end OSR.Rubi
