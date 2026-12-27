module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules001To002OfTwoQuadraticBinomialPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules003To005OfXPowerAndTwoQuadraticBinomialPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules006To008OfXPowerAndTwoQuadraticBinomialPowersByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules009To011WithPowersOfXAndQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules015To020WithPowersOfXAndQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules021To022OfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.ComplexFourthRootQuadraticNumerators
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ThreeQuarterPowers

/-!
# Quotients of `x` and `x²` by a power of a quadratic binomial and another one over ℂ

The closed forms of `x/((a + b x²)^(1/4) (c + d x²))` and `x²/((a + b x²)^(3/4) (c + d x²))` for `b c = 2 a d` hold off the cuts of their
inverse functions. The printed rules leave out points where an argument lies on a cut.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

private theorem one_le_two_mul_inv_sqrt_two : 1 ≤ 2 * (√2)⁻¹ := by
  rw [← div_eq_mul_inv, Real.div_sqrt]; exact Real.one_le_sqrt.2 one_le_two

private theorem one_le_two_mul_inv_sqrt_two_mul_fourth_root : 1 ≤ 2 * (√2 * 3 ^ (4⁻¹ : ℝ))⁻¹ := by
  have h2 : 0 < √2 := by positivity
  have h3 : (0 : ℝ) < 3 ^ (4⁻¹ : ℝ) := by positivity
  have h4 : ((3 : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h : √2 * 3 ^ (4⁻¹ : ℝ) ≤ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [mul_pow, h4, show (√2) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact h

/-- Keep the printed expression and leave out the cuts of its inverse functions. -/
def rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)))]
  description := "Antiderivative of x over a fourth root and a quadratic binomial, off the cuts of its inverse functions" }

def rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ⟨-, -, hm2⟩, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "a" ∈ Complex.slitPlane := .inl hm2
  have hq : ((env "a") ^ (4⁻¹ : ℂ)) ^ 4 = env "a" := complex_fourth_root_pow_four _
  have q0 : (env "a") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  rcases he with rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_first_power_varies (ε := 1) (t := t) (by norm_num) hq b0 q0 (complex_sqrt_sq 2) (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hm, hu.1, s0, q0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_first_power_varies (ε := -1) (t := t) (by norm_num) hq b0 q0 (complex_sqrt_sq 2) (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hm, hu.1, s0, q0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hm2⟩, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "a" ∈ Complex.slitPlane := .inl hm2
  have hq : ((env "a") ^ (4⁻¹ : ℂ)) ^ 4 = env "a" := complex_fourth_root_pow_four _
  have q0 : (env "a") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  generalize (env "a") ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, q0, q3, d0, s0, two0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  have hh := hF.self_of_nhds
  have hu := hh.1
  have hJ := hh.2
  obtain ⟨w0, W', hW, hW'⟩ := complex_fourth_root_of_quadratic hu
  have D := hasDerivAt_fourth_root_quadratic_first_power hW hW' (complex_fourth_root_pow_four _) hq b0 q0 w0 (complex_sqrt_sq 2) d0 (by linear_combination hc) (right_ne_zero_of_mul hJ)
      (by simpa [← sub_eq_add_neg] using h1.2) (by simpa [← sub_eq_add_neg] using h2.2)
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]

/-- With `a = b = d = 1`, `c = 2` the conditions hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "c" then 2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "c" then 2 else 1) "x" v) rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  constructor
  · norm_num [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (2 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩

/-- The variant leaves something: with `a = b = d = 1`, `c = 2`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℝ with `a = b = d = 1`, `c = 2` at `x = 0`: the integrand is defined there, and the argument of the printed `arctanh` is `2/√2 > 1`. -/
theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "c" then 2 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (1) (show (2 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr, Real.rpow_neg_one] at h
    change (_ + √_) * (√2 * _ * _)⁻¹ < 1 at h
    norm_num at h
    exact h.not_ge one_le_two_mul_inv_sqrt_two

/-- The printed rule fails over ℂ with `a = b = d = 1`, `c = 2` at `x = 0`: the integrand is defined there, and the argument of the printed inverse hyperbolic tangent is `2/√2`, on the cut. -/
theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "c" then 2 else 1) 0 (rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_instance_complex .none).1 (rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_two] at h
  have e : 1 - (((1 : ℂ) ^ (4⁻¹ : ℂ)) ^ 2 + ComplexFunctions.sqrt (1 + 1 * 0 ^ 2)) * (ComplexFunctions.sqrt 2 * 1 ^ (4⁻¹ : ℂ) * (1 + 1 * 0 ^ 2) ^ (1 * 4⁻¹ : ℂ))⁻¹ =
      ((1 - 2 * (√2)⁻¹ : ℝ) : ℂ) := by
    rw [complex_sqrt_two_eq_ofReal_sqrt_two]
    norm_num [ComplexFunctions.sqrt]
  rw [e, Complex.ofReal_mem_slitPlane] at h
  linarith [one_le_two_mul_inv_sqrt_two]

theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "c" then 2 else 1) (by constants_off_cuts [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]) 0 (rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_instance_complex .none).1 (rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_two] at h
  have e : 1 - (((1 : ℂ) ^ (4⁻¹ : ℂ)) ^ 2 + ComplexFunctions.sqrt (1 + 1 * 0 ^ 2)) * (ComplexFunctions.sqrt 2 * 1 ^ (4⁻¹ : ℂ) * (1 + 1 * 0 ^ 2) ^ (1 * 4⁻¹ : ℂ))⁻¹ =
      ((1 - 2 * (√2)⁻¹ : ℝ) : ℂ) := by
    rw [complex_sqrt_two_eq_ofReal_sqrt_two]
    norm_num [ComplexFunctions.sqrt]
  rw [e, Complex.ofReal_mem_slitPlane] at h
  linarith [one_le_two_mul_inv_sqrt_two]

/-- Keep the printed expression and leave out the cuts of its inverse functions. -/
def rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)))]
  description := "Antiderivative of x^2 over a three-quarter power and a quadratic binomial, for positive b^2/a, off the cuts of its inverse functions" }

def rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ⟨-, -, -, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  have hq : ((env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  rcases he with rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_pos_varies (ε := 1) (t := t) (by norm_num) hq b0 q0 (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t] with v hu v0
    replace v0 : v ≠ 0 := by simpa using v0
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hm, hu.1, a0, q0, q3, v0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_pos_varies (ε := -1) (t := t) (by norm_num) hq b0 q0 (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t] with v hu v0
    replace v0 : v ≠ 0 := by simpa using v0
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hm, hu.1, a0, q0, q3, v0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, -, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  have hq : ((env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  generalize (env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, a0, q0, q3, d0, s0, two0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  have hh := hF.self_of_nhds
  have hu := hh.1
  have hJ := hh.2
  obtain ⟨w0, W', hW, hW'⟩ := complex_fourth_root_of_quadratic hu
  have D := hasDerivAt_fourth_root_quadratic_square_pos hW hW' (complex_fourth_root_pow_four _) hq b0 q0 w0 (fun h => h1.1.2.2 (.inl h)) d0 (by linear_combination hc) (right_ne_zero_of_mul hJ)
      (by simpa [← sub_eq_add_neg] using h1.2) (by simpa [← sub_eq_add_neg] using h2.2)
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]

/-- With `a = b = d = 1`, `c = 2` the conditions hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "c" then 2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "c" then 2 else 1) "x" v) rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  constructor
  · norm_num [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, complexWithHeads_powDefined_three_quarters_iff, three_quarters_int_or_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (2 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩

/-- The variant leaves something: with `a = b = d = 1`, `c = 2`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℝ with `a = b = d = 1`, `c = 2` at `x = 0`: the integrand is defined there, and the arguments of the printed inverse functions divide by `x`. -/
theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "c" then 2 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, real_powDefined_three_quarters_iff, real_three_quarters_int_or_iff, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (1) (show (2 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, zero_mul, not_true_eq_false, or_self, and_false, false_and] at h

/-- The printed rule fails over ℂ with `a = b = d = 1`, `c = 2` at `x = 0`: the integrand is defined there, and the argument of the printed inverse hyperbolic tangent divides by `x`. -/
theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "c" then 2 else 1) 0 (rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).1 (rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm] at h
  read_rule at h
  simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, zero_mul, not_true_eq_false, or_self, and_false, false_and] at h

theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "c" then 2 else 1) (by constants_off_cuts [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm]) 0 (rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).1 (rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm] at h
  read_rule at h
  simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, zero_mul, not_true_eq_false, or_self, and_false, false_and] at h

/-- Keep the printed expression and leave out the cuts of its inverse functions. -/
def rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)))]
  description := "Antiderivative of x^2 over a three-quarter power and a quadratic binomial, for negative b^2/a, off the cuts of its inverse functions" }

def rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ⟨-, -, -, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = -env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  rcases he with rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_neg_varies (ε := 1) (t := t) (by norm_num) hq b0 q0 (complex_sqrt_sq 2) (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hm, hu.1, a0, s0, q0, q3, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_neg_varies (ε := -1) (t := t) (by norm_num) hq b0 q0 (complex_sqrt_sq 2) (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hm, hu.1, a0, s0, q0, q3, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, -, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = -env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  generalize (-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, a0, q0, q3, d0, s0, two0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  have hh := hF.self_of_nhds
  have hu := hh.1
  have hJ := hh.2
  obtain ⟨w0, W', hW, hW'⟩ := complex_fourth_root_of_quadratic hu
  have D := hasDerivAt_fourth_root_quadratic_square_neg hW hW' (complex_fourth_root_pow_four _) hq b0 q0 w0 (complex_sqrt_sq 2) d0 (by linear_combination hc) (right_ne_zero_of_mul hJ)
      (by simpa [← sub_eq_add_neg] using h1.2) (by simpa [← sub_eq_add_neg] using h2.2)
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]

/-- With `a = -1`, `b = d = 1`, `c = -2` the conditions hold, and the integrand is defined near `x = 2`. -/
theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) "x" v) rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  constructor
  · norm_num [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, complexWithHeads_powDefined_three_quarters_iff, three_quarters_int_or_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => -2 + v ^ 2) 2 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (-2 + 2 ^ 2 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩

/-- The variant leaves something: with `a = -1`, `b = d = 1`, `c = -2`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℝ with `a = -1`, `b = d = 1`, `c = -2` at `x = 2`: the integrand is defined there, and the argument of the printed `arctanh` is `2/(√2 3^(1/4)) > 1`. -/
theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) 2 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, real_powDefined_three_quarters_iff, real_three_quarters_int_or_iff, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => -2 + v ^ 2) 2 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num)), c2.eventually_ne (show (-2 + 2 ^ 2 : ℝ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr] at h
    change _ * _ * (√2 * _) ^ (-1 : ℝ) < 1 at h
    refine h.not_ge (one_le_two_mul_inv_sqrt_two_mul_fourth_root.trans_eq ?_)
    norm_num [Real.rpow_neg_one]

/-- The printed rule fails over ℂ with `a = -1`, `b = d = 1`, `c = -2` at `x = 2`: the integrand is defined there, and the argument of the printed inverse hyperbolic tangent is `2/(√2 3^(1/4))`, on the cut. -/
theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) 2 (rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).1 (rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_two] at h
  have e : 1 - (-1 * 1 ^ 2 * (-1 : ℂ)⁻¹) ^ (4⁻¹ : ℂ) * 2 * (ComplexFunctions.sqrt 2 * (-1 + 1 * 2 ^ 2) ^ (1 * 4⁻¹ : ℂ))⁻¹ =
      ((1 - 2 * (√2 * 3 ^ (4⁻¹ : ℝ))⁻¹ : ℝ) : ℂ) := by
    have h3 : (-1 + 1 * 2 ^ 2 : ℂ) ^ (1 * 4⁻¹ : ℂ) = ((3 ^ (4⁻¹ : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by norm_num)]
      norm_num
    rw [complex_sqrt_two_eq_ofReal_sqrt_two, h3]
    norm_num
  change _ - _ ∈ Complex.slitPlane at h
  rw [e, Complex.ofReal_mem_slitPlane] at h
  linarith [one_le_two_mul_inv_sqrt_two_mul_fourth_root]

theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) (by constants_off_cuts [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm]) 2 (rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).1 (rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_two] at h
  have e : 1 - (-1 * 1 ^ 2 * (-1 : ℂ)⁻¹) ^ (4⁻¹ : ℂ) * 2 * (ComplexFunctions.sqrt 2 * (-1 + 1 * 2 ^ 2) ^ (1 * 4⁻¹ : ℂ))⁻¹ =
      ((1 - 2 * (√2 * 3 ^ (4⁻¹ : ℝ))⁻¹ : ℝ) : ℂ) := by
    have h3 : (-1 + 1 * 2 ^ 2 : ℂ) ^ (1 * 4⁻¹ : ℂ) = ((3 ^ (4⁻¹ : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by norm_num)]
      norm_num
    rw [complex_sqrt_two_eq_ofReal_sqrt_two, h3]
    norm_num
  change _ - _ ∈ Complex.slitPlane at h
  rw [e, Complex.ofReal_mem_slitPlane] at h
  linarith [one_le_two_mul_inv_sqrt_two_mul_fourth_root]

end OSR.Rubi
