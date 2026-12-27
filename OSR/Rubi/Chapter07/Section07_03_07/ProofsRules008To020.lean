module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
public import OSR.Toolkit.CutResultLaws
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Rubi.Chapter07.Section07_03_07.Lemmas.ArtanhOverSqrtQuadratic -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules001To002WithArccothOrArctanhOfBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules003To005WithPowersOfX -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules006To007WithArccothOrArctanh -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules009To012OfArctanhOfExpAndArccothOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules018To020WithPowersOfArccothOrArctanhOfQuotientOfXBySqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules023To024OfSqrtQuadraticBinomialByRewriting -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhByParts
import OSR.Toolkit.ArctanhLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 7.3.7: `arctanh (c x/√(a + c² x²))` and `arctanh (1/(a + b f^(c + d x)))`

The arctanh of a number on its branch cut has no value, so only the cuts of the logarithms in the results are left out.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `arctanh u` as a difference of logarithms. -/
def Section07_03_07.ArctanhIsLogarithmDifference (I : FieldInterpretation 𝕜) : Prop :=
  ∀ u, I.fnDefined .arctanh u → I.lnDefined (1 + 1 * u) ∧ I.lnDefined (1 + -1 * 1 * u) ∧
    I.fn .arctanh u = 1 * 2⁻¹ * I.ln (1 + 1 * u) + -1 * 1 * 2⁻¹ * I.ln (1 + -1 * 1 * u)

theorem Section07_03_07.arctanhIsLogarithmDifference_real (E : HeadInterpretation ℝ) : ArctanhIsLogarithmDifference (FieldInterpretation.real.withHeadInterpretation E) := fun u h => by
  have h' : -1 < u ∧ u < 1 := h
  rw [show 1 + 1 * u = 1 + u by ring, show 1 + -1 * 1 * u = 1 - u by ring]
  refine ⟨(by linarith : 0 < 1 + u), (by linarith : 0 < 1 - u), (Section07_03_02.arctanh_eq_half_real_log_sub_log E u h).trans ?_⟩
  change _ = 1 * 2⁻¹ * Real.log (1 + u) + -1 * 1 * 2⁻¹ * Real.log (1 - u)
  ring

theorem Section07_03_07.arctanhIsLogarithmDifference_complex (E : HeadInterpretation ℂ) : ArctanhIsLogarithmDifference (FieldInterpretation.complex.withHeadInterpretation E) := fun u h => by
  have h' : 1 + u ∈ Complex.slitPlane ∧ 1 - u ∈ Complex.slitPlane := h
  rw [show 1 + 1 * u = 1 + u by ring, show 1 + -1 * 1 * u = 1 - u by ring]
  refine ⟨Complex.slitPlane_ne_zero h'.1, Complex.slitPlane_ne_zero h'.2, ?_⟩
  change (Complex.log (1 + u) - Complex.log (1 - u)) / 2 = 1 * 2⁻¹ * Complex.log (1 + u) + -1 * 1 * 2⁻¹ * Complex.log (1 - u)
  ring

theorem rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_of_laws (L : InterpretationLaws I P) (H : Section07_03_07.ArctanhIsLogarithmDifference I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule008ArccothOfLinearInExpExpansion.x rubi07_03_07Rule008ArccothOfLinearInExpExpansion.conditions rubi07_03_07Rule008ArccothOfLinearInExpExpansion.body rubi07_03_07Rule008ArccothOfLinearInExpExpansion.result rubi07_03_07Rule008ArccothOfLinearInExpExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule008ArccothOfLinearInExpExpansion] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hw, hs⟩ := ht
  obtain ⟨h1, h2, h3⟩ := H _ hs
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun _ _ _ => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hw, h1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hw, h2, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [two, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · rw [h3]
    ring

theorem rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule008ArccothOfLinearInExpExpansion.heads rubi07_03_07Rule008ArccothOfLinearInExpExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule008ArccothOfLinearInExpExpansion.heads], fun E _ => rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (Section07_03_07.arctanhIsLogarithmDifference_real E) two_ne_zero⟩

theorem rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule008ArccothOfLinearInExpExpansion.heads rubi07_03_07Rule008ArccothOfLinearInExpExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c", "d"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule008ArccothOfLinearInExpExpansion.heads], fun E _ => rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (Section07_03_07.arctanhIsLogarithmDifference_complex E) two_ne_zero⟩

theorem rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion_holds_of_laws (L : InterpretationLaws I P) (H : Section07_03_07.ArctanhIsLogarithmDifference I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.x rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.conditions rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.body rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.result rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, hw, hs⟩ := ht
  obtain ⟨h1, h2, h3⟩ := H _ hs
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun _ _ _ => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hm, hw, h1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hm, hw, h2, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [two, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · rw [h3]
    ring

theorem rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.heads rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.heads], fun E _ => rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (Section07_03_07.arctanhIsLogarithmDifference_real E) two_ne_zero⟩

theorem rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.heads rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c", "d"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.heads], fun E _ => rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (Section07_03_07.arctanhIsLogarithmDifference_complex E) two_ne_zero⟩

/-- `arctanh w` and `arctanh (1/w)` have the derivative `c/√(a + c² x²)` for `w = c x/√(a + c² x²)`. -/
theorem Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) {a b c t : 𝕜} (hb : b = c ^ 2) (h : I.rootDefined (a + b * t ^ 2) 2)
    (r0 : I.root (a + b * t ^ 2) 2 ≠ 0) :
    (I.fnDefined .arctanh (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) →
      HasDerivAt (fun v => I.fn .arctanh (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)) (c * (I.root (a + b * t ^ 2) 2)⁻¹) t) ∧
    (c * t * (I.root (a + b * t ^ 2) 2)⁻¹ ≠ 0 → I.fnDefined .arctanh (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)⁻¹ →
      HasDerivAt (fun v => I.fn .arctanh (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)⁻¹) (c * (I.root (a + b * t ^ 2) 2)⁻¹) t) := by
  have q := A.root_sq _ h
  have u0 : a + b * t ^ 2 ≠ 0 := q ▸ pow_ne_zero 2 r0
  have du : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have dr : HasDerivAt (fun v => I.root (a + b * v ^ 2) 2) (2⁻¹ * (I.root (a + b * t ^ 2) 2)⁻¹ * (b * (2 * t))) t := hasDerivAt_fun_comp (f := fun v => a + b * v ^ 2) (A.root _ h u0) du
  have dw : HasDerivAt (fun v => c * v * (I.root (a + b * v ^ 2) 2)⁻¹) (c * a * ((I.root (a + b * t ^ 2) 2)⁻¹) ^ 3) t := by
    refine (((hasDerivAt_id' t).const_mul c).fun_mul (dr.fun_inv r0)).congr_deriv ?_
    generalize I.root (a + b * t ^ 2) 2 = r at *
    field_simp
    linear_combination c * q
  have e : 1 - (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 →
      c * a * ((I.root (a + b * t ^ 2) 2)⁻¹) ^ 3 * (1 - (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2)⁻¹ =
        c * (I.root (a + b * t ^ 2) 2)⁻¹ := by
    intro h1
    generalize I.root (a + b * t ^ 2) 2 = r at *
    have e1 : 1 - (c * t * r⁻¹) ^ 2 = a * (r⁻¹) ^ 2 := by
      field_simp
      linear_combination q + t ^ 2 * hb
    rw [e1] at h1 ⊢
    have a0 := left_ne_zero_of_mul h1
    field_simp
  exact ⟨fun h => let ⟨h1, h2⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A dw).1 h; h2.congr_deriv (e h1),
    fun w0 h => let ⟨h1, h2⟩ := (hasDerivAt_arctanh_comp_and_arctanh_inv_comp A dw).2 w0 h; h2.congr_deriv (e h1)⟩

theorem rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.x rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.result rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hr, r0⟩, hs⟩ := ht
  have hAU := (hasDerivAt_id' t).fun_mul ((Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt A two hc hr r0).1 hs)
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, hs, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · ring

theorem rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_off_all_cuts

theorem rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.heads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04 .real :=
  rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real

theorem rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.heads rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04 .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_off_all_cuts

theorem rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (A : InverseFunctionDerivativeLaws I) (two : (2 : 𝕜) ≠ 0) :
    ReductionHoldsForAllExponents I P rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.x rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.result rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hs⟩ := ht
  have hAU := (hasDerivAt_id' t).fun_mul ((Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt A two hc hr r0).2 w0 hs)
  refine ⟨_, fun _ => -1 * env "c", _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, w0, hs, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · ring

theorem rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero⟩

theorem rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero⟩

/-- `ln|x|` for `ln(x)`. -/
def rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm : CalculusRule := {rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction with
  id := rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app1 .abs (.var "x"))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
  offCutComplex := []}

/-- The heads `rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm` uses. -/
noncomputable def rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads : List HeadSemantics := []

/-- `ln|x|` for `ln(x)`. -/
def rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm : CalculusRule := {rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction with
  id := rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.app1 .abs (.var "x"))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
  offCutComplex := []}

/-- The heads `rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm` uses. -/
noncomputable def rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm, rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hr, r0⟩, hs⟩, x0⟩ := ht
  have hY := (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero hc hr r0).1 hs
  have DL := (ln_defined_abs_real E t).2 x0
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((IsLogarithmOn.real_ln_abs E).deriv t x0), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨⟨abs_defined_real _ _, DL⟩, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hs⟩, abs_defined_real _ _, DL⟩

theorem rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm, rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, x0⟩ := ht
  have hY := (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.real_with_heads E) two_ne_zero hc hr r0).2 w0 hs
  have DL := (ln_defined_abs_real E t).2 x0
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((IsLogarithmOn.real_ln_abs E).deriv t x0), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨⟨abs_defined_real _ _, DL⟩, hr, r0⟩
  · exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, abs_defined_real _ _, DL⟩

/-- `ln(v)` over ℂ, off its cut. -/
theorem Section07_03_07.isLogarithmOn_complex (E : HeadInterpretation ℂ) : IsLogarithmOn (FieldInterpretation.complex.withHeadInterpretation E).ln (· ∈ Complex.slitPlane) :=
  ⟨fun _ h => Complex.slitPlane_ne_zero h, fun _ h => Complex.hasDerivAt_log h⟩

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction .complex := by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads])
    (fun E => branchCutsAreThin_of_moves (by decide)) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨hr, r0⟩, hs⟩, x0⟩, sx⟩ := ht
  have hY := (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero hc hr r0).1 hs
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((Section07_03_07.isLogarithmOn_complex E).deriv t sx), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨Complex.slitPlane_ne_zero sx, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hs⟩, Complex.slitPlane_ne_zero sx⟩

theorem rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_off_all_cuts

theorem rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04.heads rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04 .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_off_all_cuts

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads])
    (fun E => branchCutsAreThin_of_moves (by decide)) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, x0⟩, sx⟩ := ht
  have hY := (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero hc hr r0).2 w0 hs
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((Section07_03_07.isLogarithmOn_complex E).deriv t sx), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨Complex.slitPlane_ne_zero sx, hr, r0⟩
  · exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, Complex.slitPlane_ne_zero sx⟩

/-- `rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm` with the sign of the derivative of `arctanh (1/w)`. -/
def rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected : CalculusRule := {rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm with
  id := rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.id ++ "Corrected"
  result := .app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .ln (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  offCutComplex := [.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))]}

/-- The heads `rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected` uses. -/
noncomputable def rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.heads : List HeadSemantics := []

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads]) (fun E _ => ?_) fun E _ env hc t hF => ?_
  · refine branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF => ?_
    simp only [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm] at hc hF ⊢
    read_rule at hc hF ⊢
    refine ⟨fun v => env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "b" * v ^ 2) 2)⁻¹, hF.mono fun v hv => ?_⟩
    obtain ⟨⟨_, ⟨hr, r0⟩, hs⟩, hy⟩ := hv
    exact ⟨⟨⟨hr, r0⟩, hs⟩, (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero hc.1 hr r0).1 hs,
      mul_ne_zero hc.2 (inv_ne_zero r0)⟩
  simp only [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨_, ⟨hr, r0⟩, hs⟩, hy⟩, sy⟩ := hF.self_of_nhds
  have hY : HasDerivAt (fun v => (complexAwayFromLogCut E).fn .arctanh (env "c" * v * ((complexAwayFromLogCut E).root (env "a" + env "b" * v ^ 2) 2)⁻¹))
      (env "c" * ((complexAwayFromLogCut E).root (env "a" + env "b" * t ^ 2) 2)⁻¹) t :=
    (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero hc.1 hr r0).1 hs
  have y0 := right_ne_zero_of_mul hy
  have hc0 := hc.2
  refine ⟨_, _, ((IsLogarithmOn.complex_away_from_log_cut E).comp hY sy).const_mul (1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    generalize (complexAwayFromLogCut E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, _⟩, sy⟩ := hv
    exact ⟨hc0, HA, sy⟩

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.heads rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.heads]) (fun E _ => ?_) fun E _ env hc t hF => ?_
  · refine branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF => ?_
    simp only [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm] at hc hF ⊢
    read_rule at hc hF ⊢
    refine ⟨fun v => env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "b" * v ^ 2) 2)⁻¹, hF.mono fun v hv => ?_⟩
    obtain ⟨⟨_, ⟨⟨hr, r0⟩, w0⟩, hs⟩, hy⟩ := hv
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul w0)
    exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero hc hr r0).2 w0 hs,
      mul_ne_zero c0 (inv_ne_zero r0)⟩
  simp only [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨_, ⟨⟨hr, r0⟩, w0⟩, hs⟩, hy⟩, sy⟩ := hF.self_of_nhds
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul w0)
  have hY : HasDerivAt (fun v => (complexAwayFromLogCut E).fn .arctanh (env "c" * v * ((complexAwayFromLogCut E).root (env "a" + env "b" * v ^ 2) 2)⁻¹)⁻¹)
      (env "c" * ((complexAwayFromLogCut E).root (env "a" + env "b" * t ^ 2) 2)⁻¹) t :=
    (Section07_03_07.hasDerivAt_arctanh_and_arccoth_linear_div_sqrt (InverseFunctionDerivativeLaws.complex_with_heads E) two_ne_zero hc hr r0).2 w0 hs
  have y0 := right_ne_zero_of_mul hy
  have hc0 := c0
  refine ⟨_, _, ((IsLogarithmOn.complex_away_from_log_cut E).comp hY sy).const_mul ((env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    generalize (complexAwayFromLogCut E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, _⟩, sy⟩ := hv
    exact ⟨hc0, HA, sy⟩

end OSR.Rubi
