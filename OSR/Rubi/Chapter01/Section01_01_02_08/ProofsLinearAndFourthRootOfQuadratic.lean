module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules088To093WithPowersOfLinearAndQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules094To096OfLinearPowerByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules097To099OfXPowerAndLinearPowerAndQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules100To103WithPowersOfXAndLinearAndQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.ComplexLinearFourthRootQuadratic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.LinearFourthRootQuadratic
import OSR.Toolkit.RealLinearFourthRootQuadratic
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ThreeQuarterPowers

/-!
# `x` over a linear binomial and the three-quarter power of a quadratic one over ℝ and ℂ

The closed form for `b c² + 2 a d² = 0` holds over ℂ off the cuts of its inverse functions and the poles of their arguments. Over ℝ it holds
with the reciprocal argument of the inverse tangent. The printed rule leaves out points where the printed argument has a pole.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression and leave out the cuts of its inverse functions and the poles of their arguments. -/
def rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm with
  id := rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))) (.int 2)))]
  description := "Fourth-root antiderivative with b c^2 + 2 a d^2 = 0, off the cuts of its inverse functions" }

def rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, ⟨-, -, hm2⟩, c0, d0, b0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "a" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "a") ^ (4⁻¹ : ℂ)) ^ 4 = -env "a" := by rw [complex_fourth_root_pow_four]; ring
  have q0 : (-1 * env "a") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have hA : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  have K1 := linear_fourth_root_varies (ε := 1) (by norm_num) hq (by linear_combination hc) b0 c0 d0 q0 hA
  have K2 := linear_fourth_root_varies (ε := -1) (by norm_num) hq (by linear_combination hc) b0 c0 d0 q0 hA
  rcases he with rfl | rfl
  · refine ⟨?_, K1.2.congr fun v => by simp [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, sub_eq_add_neg]⟩
    filter_upwards [nhdsWithin_le_nhds hA, K1.1] with v hu hv
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [neg_mul, one_mul, neg_neg, sub_eq_add_neg] at hv hm ⊢
    simp only [hm, hu, hv, not_false_eq_true, true_or, true_and, and_true]
  · refine ⟨?_, K2.2.congr fun v => by simp [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, sub_eq_add_neg]⟩
    filter_upwards [nhdsWithin_le_nhds hA, K2.1] with v hu hv
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [neg_mul, one_mul, neg_neg, sub_eq_add_neg] at hv hm ⊢
    simp only [hm, hu, hv, not_false_eq_true, true_or, true_and, and_true]

theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hm2⟩, c0, d0, b0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "a" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "a") ^ (4⁻¹ : ℂ)) ^ 4 = -env "a" := by rw [complex_fourth_root_pow_four]; ring
  have q0 : (-1 * env "a") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  generalize (-1 * env "a") ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, q0, d0, two0, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  have hh := hF.self_of_nhds
  obtain ⟨w0, W', hW, e⟩ := complex_fourth_root_of_quadratic hh.1
  have L0 : c + d * t ≠ 0 := left_ne_zero_of_mul hh.2
  have D := (hasDerivAt_linear_fourth_root (U := Complex.slitPlane) (a := a) (b := b) (by simp [Complex.slitPlane]) hasDerivAt_complex_arctan_one_add_one_mul_sq
    hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq hq (by linear_combination hc) c0 d0 q0 hW w0 L0 (complex_fourth_root_pow_four _) e
    (by simpa [sub_eq_add_neg] using h1.1.2.2) (by simpa using h2.1.2.2) (by simpa [sub_eq_add_neg] using h1.2) (by simpa using h2.2)).2
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, neg_neg, sub_eq_add_neg]

/-- At `a = -1`, `b = 2`, `c = d = 1` the conditions hold, and the integrand is defined near `x = 1 + √3`. -/
theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "a" then -1 else if s = "b" then 2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (1 + ((√3 : ℝ) : ℂ)), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "a" then -1 else if s = "b" then 2 else 1) "x" v) rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have p3 : 0 < √3 := by positivity
  constructor
  · norm_num [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, three_quarters_int_or_iff,
    complexWithHeads_powDefined_three_quarters_iff, complex_cpow_three_quarters, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + 2 * v ^ 2) (1 + ((√3 : ℝ) : ℂ)) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v) (1 + ((√3 : ℝ) : ℂ)) := by fun_prop
    have e1 : -1 + 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 = ((7 + 4 * √3 : ℝ) : ℂ) := by push_cast; linear_combination 2 * h3
    have e2 : 1 + (1 + ((√3 : ℝ) : ℂ)) = ((2 + √3 : ℝ) : ℂ) := by push_cast; ring
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by change _ + _ ∈ _; rw [e1, Complex.ofReal_mem_slitPlane]; positivity)),
      c2.eventually_ne (by change _ + _ ≠ _; rw [e2]; exact Complex.ofReal_ne_zero.2 (by positivity))] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (pow_ne_zero 3 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))))⟩

/-- The variant leaves something: with `a = -1`, `b = 2`, `c = d = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℝ at `a = -1`, `b = 2`, `c = d = 1` and `x = 1 + √3`: the integrand is defined there, and the
argument of the printed `arctan` divides by `1 + x - √(2 x² - 1) = 0`. -/
theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_not_holds_real : ¬rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  have sr (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : 0 < √3 := by positivity
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then -1 else if s = "b" then 2 else 1) (1 + √3) ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, real_powDefined_three_quarters_iff, real_three_quarters_int_or_iff, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + 2 * v ^ 2) (1 + √3) := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => 1 + v) (1 + √3) := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by nlinarith)), c2.eventually_ne (show 1 + (1 + √3) ≠ 0 by positivity)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Real.rpow_pos_of_pos h1 _).ne'⟩
  · dsimp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm] at h
    read_rule at h
    simp only [pr, pn, toInt, p4, sr, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff,
      Real.rpow_neg_one, Real.rpow_two, one_mul, or_self, true_and, true_or] at h
    refine h.1.2.1.2.2 ?_
    change _ + _ * √_ = 0
    rw [show (-1 : ℝ) + 2 * (1 + √3) ^ 2 = (2 + √3) ^ 2 by linear_combination h3, Real.sqrt_sq (by positivity)]
    norm_num
    ring

/-- The printed rule fails over ℂ at the same point as over ℝ. -/
theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_not_holds_complex : ¬rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : 0 < √3 := by positivity
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then -1 else if s = "b" then 2 else 1) (1 + ((√3 : ℝ) : ℂ)) (rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_instance_complex .none).1 (rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm] at h
  read_rule at h
  simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, sq, sr, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
    exists_int_eq_two_iff, inv_four_int_or_iff, Complex.cpow_neg_one, Complex.cpow_two, one_mul, or_self, true_and, true_or] at h
  refine h.1.2.1.2.2 ?_
  have e : ComplexFunctions.sqrt (-1 + 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2) = ((2 + √3 : ℝ) : ℂ) := by
    rw [show (-1 : ℂ) + 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 = (((2 + √3) ^ 2 : ℝ) : ℂ) by
      rw [show (2 + √3) ^ 2 = -1 + 2 * (1 + √3) ^ 2 by linear_combination -h3]; push_cast; ring,
      complex_sqrt_ofReal (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  norm_num
  ring

theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : 0 < √3 := by positivity
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "a" then -1 else if s = "b" then 2 else 1) (by constants_off_cuts [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm]) (1 + ((√3 : ℝ) : ℂ)) (rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_instance_complex .none).1 (rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm] at h
  read_rule at h
  simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, sq, sr, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
    exists_int_eq_two_iff, inv_four_int_or_iff, Complex.cpow_neg_one, Complex.cpow_two, one_mul, or_self, true_and, true_or] at h
  refine h.1.2.1.2.2 ?_
  have e : ComplexFunctions.sqrt (-1 + 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2) = ((2 + √3 : ℝ) : ℂ) := by
    rw [show (-1 : ℂ) + 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 = (((2 + √3) ^ 2 : ℝ) : ℂ) by
      rw [show (2 + √3) ^ 2 = -1 + 2 * (1 + √3) ^ 2 by linear_combination -h3]; push_cast; ring,
      complex_sqrt_ofReal (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  norm_num
  ring

/-- Take the reciprocal of the argument of the inverse tangent, which has no poles, and change the sign. -/
def rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected : CalculusRule := { rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm with
  id := rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm.id ++ "ReciprocalArctangentCorrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int 2))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 3))) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .add (.app2 .mul (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int 2))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 3))) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.pow (.pow (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))))
  description := "Fourth-root antiderivative with b c^2 + 2 a d^2 = 0, with an argument of the inverse tangent that has no poles" }

def rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected_holds_real : rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  dsimp only [rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedFormReciprocalArctangentCorrected, rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have pn : ∀ u, (PowerExtension.realWithHeads E).powDefined u (-1) ↔ ¬u = 0 := fun u => (root_quadratic_readings_real).2.1 u
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have toInt : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).toInt? u = intValue? u := fun _ => rfl
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have hr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh u = Real.artanh u := fun _ => rfl
  have hd : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh u ↔ -1 < u ∧ u < 1 := fun _ => Iff.rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq, pr, pn, p1, p3, p4, toInt, ar, ad, hr, hd, sq, sr, realWithHeads_lt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, real_three_quarters_int_or_iff, Real.rpow_neg_one, Real.rpow_two, Real.rpow_ofNat, one_mul, true_or, true_and, and_true, or_self] at hc hF ⊢
  obtain ⟨hc, a1, c0, d0, b0⟩ := hc
  have q1 : 0 < -1 * env "a" := by linarith
  have q0 := Real.rpow_pos_of_pos q1 (4⁻¹ : ℝ)
  have hq : ((-1 * env "a") ^ (4⁻¹ : ℝ)) ^ 4 = -env "a" := by rw [← Real.rpow_natCast, ← Real.rpow_mul q1.le]; norm_num
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨h1, left_ne_zero_of_mul h2⟩ : 0 < env "a" + env "b" * v ^ 2 ∧ env "c" + env "d" * v ≠ 0)
  have key := fun v (hv : 0 < env "a" + env "b" * v ^ 2 ∧ env "c" + env "d" * v ≠ 0) =>
    real_linear_fourth_root hq (by linear_combination hc) c0 d0 q0 hv.1 hv.2
  generalize (-1 * env "a") ^ (4⁻¹ : ℝ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2.2.2, by rw [(fourth_root_square_cube near.self_of_nhds.1).2], near.mono fun v hv => ?_⟩
  obtain ⟨w0, n2, h3, -⟩ := key v hv
  have u0 := hv.1.le
  have w1 := w0.ne'
  have q2 := q0.ne'
  rw [← (fourth_root_square_cube hv.1).1] 
  constructor
  · simp only [q1, hv.1, u0, h3, n2, c0, d0, q2, w1, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self]
  · simp only [neg_mul, one_mul, sub_eq_add_neg]

end OSR.Rubi
