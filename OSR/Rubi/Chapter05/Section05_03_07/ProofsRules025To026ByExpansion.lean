module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules001To002WithArccotOrArctanOfBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules005To012OfArctanOrArccotOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules016To017WithPowersOfXByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules019To021WithPowersOfQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules026To050OfLinearPowerByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.ArctanHalf

@[expose] public section

/-!
# Rubi section 5.3.7: `arctan (v ± √(v² + 1))` and `arctan (1/(v ± √(v² + 1)))`, over ℂ

Both hold wherever the integrand has a value: nothing has to be left out.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Where the square root has a value, and `v² + 1` is not zero. -/
theorem Section05_03_07.arctan_add_sign_mul_sqrt_complex {v s : ℂ} (hs : s ^ 2 = 1) (hr : FieldInterpretation.complex.rootDefined (v ^ 2 + 1) 2) (h0 : v ^ 2 + 1 ≠ 0) :
    FieldInterpretation.complex.arctanDefined v ∧
      FieldInterpretation.complex.arctan (v + s * FieldInterpretation.complex.root (v ^ 2 + 1) 2) =
        FieldInterpretation.complex.pi * s * 4⁻¹ + 2⁻¹ * FieldInterpretation.complex.arctan v ∧
      FieldInterpretation.complex.arctan (v + s * FieldInterpretation.complex.root (v ^ 2 + 1) 2)⁻¹ =
        FieldInterpretation.complex.pi * s * 4⁻¹ - 2⁻¹ * FieldInterpretation.complex.arctan v := by
  obtain ⟨-, -, h3, h4⟩ := arctan_add_sqrt_sq_add_one hs (hr.2.resolve_right h0)
  have h1 : 1 + v ^ 2 ∈ Complex.slitPlane := by rw [add_comm]; exact hr.2.resolve_right h0
  exact ⟨h1, h3, h4⟩

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_off_all_cuts : rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.HoldsOffAllCuts .complex := by
  have L := InterpretationLaws.complex
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.conditions rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.body rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.result rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.integrals
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one,
    Int.cast_ofNat, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl⟩ := hc
  obtain ⟨hr, hA⟩ := hF
  obtain ⟨h1, h2, -⟩ := Section05_03_07.arctan_add_sign_mul_sqrt_complex hs hr fun h0 => by
    have h3 := L.root_sq _ hr
    rw [h0] at h3
    have h4 : FieldInterpretation.complex.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    rw [h0, h4, mul_zero, add_zero] at hA
    exact Complex.slitPlane_ne_zero hA (by linear_combination h0)
  exact ⟨h1, by rw [h2]; ring⟩

open OSR.Calculus in
/-- `rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.withConstantsOffCut with id := "integration.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut" }

/-- The heads of `rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut`. -/
noncomputable def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_off_all_cuts

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_off_all_cuts : rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.HoldsOffAllCuts .complex := by
  have L := InterpretationLaws.complex
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.conditions rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.body rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.result rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.integrals
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl⟩ := hc
  obtain ⟨⟨hr, hz⟩, hA⟩ := hF
  obtain ⟨h1, -, h2⟩ := Section05_03_07.arctan_add_sign_mul_sqrt_complex hs hr fun h0 => by
    have h3 := L.root_sq _ hr
    rw [h0] at h3
    have h4 : FieldInterpretation.complex.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    rw [h0, h4, mul_zero, add_zero] at hA hz
    have h5 : v⁻¹ ^ 2 = -1 := by
      rw [inv_pow, show v ^ 2 = -1 by linear_combination h0, inv_neg, inv_one]
    exact Complex.slitPlane_ne_zero hA (by linear_combination h5)
  exact ⟨h1, by rw [h2]; ring⟩

open OSR.Calculus in
/-- `rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.withConstantsOffCut with id := "integration.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut" }

/-- The heads of `rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut`. -/
noncomputable def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_off_all_cuts

end OSR.Rubi
