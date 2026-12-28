module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules001To002WithArccotOrArctanOfBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules005To012OfArctanOrArccotOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules016To017WithPowersOfXByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules019To021WithPowersOfQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules026To050OfLinearPowerByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.ArctanHalf
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.SlitRoots
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.WithoutHeads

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

/-- `z` is off the cuts of `arctan` if `z + 1/z` is not imaginary. -/
private theorem Section05_03_07.arctan_defined_of_add_inv {z : ℂ} (h : (z + z⁻¹).re ≠ 0) : 1 + z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hn
  simp only [not_or, not_lt, not_not, pow_two, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.add_im, Complex.one_im, Complex.mul_im] at hn
  refine h ?_
  have hx : z.re = 0 := by
    rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith [hn.2]) with h | h
    · exact h
    · rw [h] at hn; nlinarith [hn.1, sq_nonneg z.re]
  simp [hx]

/-- With `w = v² + 1` off the cut the arguments `v ± √w` and `1/(v ± √w)` are off the cuts of `arctan`. -/
private theorem Section05_03_07.arguments_off_cuts {v s : ℂ} (hs : s ^ 2 = 1) (h : v ^ 2 + 1 ∈ Complex.slitPlane) :
    1 + (v + s * ComplexFunctions.sqrt (v ^ 2 + 1)) ^ 2 ∈ Complex.slitPlane ∧
      1 + ((v + s * ComplexFunctions.sqrt (v ^ 2 + 1))⁻¹) ^ 2 ∈ Complex.slitPlane := by
  have hq := complex_sqrt_sq (v ^ 2 + 1)
  have hp := complex_sqrt_re h
  generalize ComplexFunctions.sqrt (v ^ 2 + 1) = q at *
  have hi : (v + s * q)⁻¹ = s * q - v := inv_eq_of_mul_eq_one_right (by linear_combination q ^ 2 * hs + hq)
  have hre : (v + s * q + (v + s * q)⁻¹).re ≠ 0 := by
    rw [hi, show v + s * q + (s * q - v) = 2 * (s * q) by ring]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans (one_pow 2).symm)) with rfl | rfl <;> simp [hp.ne']
  exact ⟨Section05_03_07.arctan_defined_of_add_inv hre, Section05_03_07.arctan_defined_of_add_inv (by rwa [inv_inv, add_comm])⟩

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
def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion with
  id := "integration.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut"
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1), .eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)),
    .or (.eq (.var "w") (.int 0)) (.offCutComplex (.var "w"))] }

/-- The heads of `rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut`. -/
noncomputable def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads .complex := by
  have h := holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_off_all_cuts
  refine holdsForAllExponentsWithHeads_of_integrand_defined (by decide) (fun E hE env hc t hF => ?_)
    (.complex_of_implied_conditions (cs := rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.conditions) (fun E _ env hc =>
      List.forall_mem_cons.2 ⟨hc _ (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut]), List.forall_mem_cons.2 ⟨hc _ (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut]), by simp⟩⟩)
      ⟨⟨by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads], by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads]⟩, fun E _ => h.2 E (by simp [HeadInterpretation.Admits])⟩)
  have K := (InterpretationLaws.complexWithHeads E).pow
  have h1 := (hc (.eq (.pow (.var "s") (.int 2)) (.int 1)) (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut])).2.2
  have h2 := (hc (.eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))) (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut])).2.2
  have h3 := hc (.or (.eq (.var "w") (.int 0)) (.offCutComplex (.var "w"))) (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut])
  replace h3 := h3.imp (fun h => h.2.2) fun h => (off_cut_of_offCutComplex (hE Heads.offCutComplex (by simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads]) _ rfl) h).2
  simp only [evalWithPowers, K.pow_two, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at h1 h2 h3
  simp [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut, rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, DefinedWithPowers, evalWithPowers,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex] at hF ⊢
  rcases h3 with h3 | h3
  · refine absurd ?_ hF.2
    have r0 : (FieldInterpretation.complex.withHeadInterpretation E).root (env "w") 2 = 0 := by
      change ComplexFunctions.sqrt (env "w") = 0
      simp [ComplexFunctions.sqrt, h3]
    have h4 : env "v" ^ 2 = -1 := by linear_combination h3 - h2
    rw [r0, mul_zero, add_zero, h4]; norm_num
  · have := (Section05_03_07.arguments_off_cuts h1 (h2 ▸ h3)).1
    rw [← h2] at this
    exact ⟨⟨hF.1, .inl h3⟩, this⟩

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
def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion with
  id := "integration.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut"
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1), .eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)),
    .or (.eq (.var "w") (.int 0)) (.offCutComplex (.var "w"))] }

/-- The heads of `rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut`. -/
noncomputable def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads .complex := by
  have h := holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_off_all_cuts
  refine holdsForAllExponentsWithHeads_of_integrand_defined (by decide) (fun E hE env hc t hF => ?_)
    (.complex_of_implied_conditions (cs := rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.conditions) (fun E _ env hc =>
      List.forall_mem_cons.2 ⟨hc _ (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut]), List.forall_mem_cons.2 ⟨hc _ (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut]), by simp⟩⟩)
      ⟨⟨by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads], by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads]⟩, fun E _ => h.2 E (by simp [HeadInterpretation.Admits])⟩)
  have K := (InterpretationLaws.complexWithHeads E).pow
  have h1 := (hc (.eq (.pow (.var "s") (.int 2)) (.int 1)) (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut])).2.2
  have h2 := (hc (.eq (.var "w") (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))) (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut])).2.2
  have h3 := hc (.or (.eq (.var "w") (.int 0)) (.offCutComplex (.var "w"))) (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut])
  replace h3 := h3.imp (fun h => h.2.2) fun h => (off_cut_of_offCutComplex (hE Heads.offCutComplex (by simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut.heads]) _ rfl) h).2
  simp only [evalWithPowers, K.pow_two, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at h1 h2 h3
  simp [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionWithConstantsOffCut, rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, DefinedWithPowers, evalWithPowers,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex] at hF ⊢
  rcases h3 with h3 | h3
  · refine absurd ?_ hF.2
    have r0 : (FieldInterpretation.complex.withHeadInterpretation E).root (env "w") 2 = 0 := by
      change ComplexFunctions.sqrt (env "w") = 0
      simp [ComplexFunctions.sqrt, h3]
    have h4 : env "v" ^ 2 = -1 := by linear_combination h3 - h2
    rw [r0, mul_zero, add_zero, K.pow_neg_one, inv_pow, h4]; norm_num
  · have := (Section05_03_07.arguments_off_cuts h1 (h2 ▸ h3)).2
    rw [← h2] at this
    rw [K.pow_neg_one]
    exact ⟨⟨⟨hF.1.1, .inl h3⟩, .inl hF.1.2⟩, this⟩

end OSR.Rubi
