module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules041To048ByExpansion
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

/-! # The four inverse-function formula with a principal cube root

Rotate `b` and `d` together and counter-rotate `x` by one third of the
angle. Both written cubics and the four inverse-function arguments
stay unchanged, as does the ratio `(bc - 10ad)/(6ad)`. The cube root
of `b/a` and the factor `x` acquire opposite phases. We require the
invariant ratio to be positive, so its square root and its `3/2` power
already avoid their cuts without rotation.

Thus the off-cut proof transports to the principal cube root of `b/a`,
including negative real `b/a`. This does not move or remove any of the
cuts of the varying roots or inverse functions.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-- Keep the varying cuts, but use the principal value of the constant cube root. -/
def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot : CalculusRule := { rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate with
  id := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "OnPositiveRatioWithPrincipalCubeRoot"
  legacyId := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.legacyId
  conditions := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions ++ [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 0)] }

def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot_holds_complex :
    rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 18)]), ("d", [([], 18)]), ("x", [([], -6)])] ?_ (by decide) (.inl (by decide)) (.inl rfl)
  have H := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts
  refine ⟨H.1, fun E hE => holdsOffBranchCutsWithPowers_iff.2 ?_⟩
  have H' := holdsOffBranchCutsWithPowers_iff.1 (H.2 E hE)
  obtain ⟨hCut, hEx, hRule⟩ := H'
  refine ⟨?_, ?_, ?_⟩
  · intro hne env hc t hF
    exact hCut hne env (fun c hm => hc c (List.mem_append_left _ hm)) t hF
  · intro env hc t hF
    exact hEx env (fun c hm => hc c (List.mem_append_left _ hm)) t hF
  · intro env hc t hF
    exact hRule env (fun c hm => hc c (List.mem_append_left _ hm)) t hF

/-- The receipt has cube-root base −1; `x=0` is a defined point of the source. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then 1 else if k = "b" then -1 else
      if k = "c" then (-10 - 6 * (Real.sqrt 3 : ℂ)) else 1
    (∀ c ∈ rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues
      .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" 0) rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.body := by
  have hq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  norm_num [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot, rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_natCast, intValue_complex_two,
    intValue_complex_neg_one, intValue_complex_three, Complex.mem_slitPlane_iff,
    Complex.I_pow_three, Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    sub_eq_add_neg, pow_two, complex_sqrt_one, complex_sqrt_ofReal (show (0 : ℝ) ≤ 7 by norm_num), hp]
  refine ⟨?_, Or.inl ?_⟩
  · exact ⟨by linarith, by nlinarith, by linarith⟩
  · linarith

/-- Keep the varying cuts, but use the principal value of the constant cube root. -/
def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot : CalculusRule := { rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate with
  id := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "OnPositiveRatioWithPrincipalCubeRoot"
  legacyId := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.legacyId
  conditions := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions ++ [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 0)] }

def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot_holds_complex :
    rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 18)]), ("d", [([], 18)]), ("x", [([], -6)])] ?_ (by decide) (.inl (by decide)) (.inl rfl)
  have H := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts
  refine ⟨H.1, fun E hE => holdsOffBranchCutsWithPowers_iff.2 ?_⟩
  have H' := holdsOffBranchCutsWithPowers_iff.1 (H.2 E hE)
  obtain ⟨hCut, hEx, hRule⟩ := H'
  refine ⟨?_, ?_, ?_⟩
  · intro hne env hc t hF
    exact hCut hne env (fun c hm => hc c (List.mem_append_left _ hm)) t hF
  · intro env hc t hF
    exact hEx env (fun c hm => hc c (List.mem_append_left _ hm)) t hF
  · intro env hc t hF
    exact hRule env (fun c hm => hc c (List.mem_append_left _ hm)) t hF

/-- The receipt has cube-root base −1; `x=2` is a defined point of the source. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "b" then 1 else
      if k = "c" then (-10 - 6 * (Real.sqrt 3 : ℂ)) else 1
    (∀ c ∈ rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues
      .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" 2) rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot.body := by
  have hq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  norm_num [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormOnPositiveRatioWithPrincipalCubeRoot, rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_natCast, intValue_complex_two,
    intValue_complex_neg_one, intValue_complex_three, Complex.mem_slitPlane_iff,
    Complex.I_pow_three, Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    sub_eq_add_neg, pow_two, complex_sqrt_one, complex_sqrt_ofReal (show (0 : ℝ) ≤ 7 by norm_num), hp]
  refine ⟨?_, Or.inl ?_⟩
  · exact ⟨by linarith, by nlinarith, by linarith⟩
  · have hs : ComplexFunctions.sqrt 7 = (Real.sqrt 7 : ℂ) := by
      simpa only [Complex.ofReal_ofNat] using (complex_sqrt_ofReal (show (0 : ℝ) ≤ 7 by norm_num))
    rw [hs]
    refine ⟨by linarith, fun h => ?_⟩
    simp at h

end OSR.Rubi
