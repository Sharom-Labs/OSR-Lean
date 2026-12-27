module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_03.Lemmas.Provenance -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule007TwoBinomialPowersReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule010TwoBinomialPowersClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule014TwoBinomialPowersTimesBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule019TwoBinomialPowersTimesBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules001To003OfTwoBinomialPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules012To013WithPowersOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules015To018OfBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules021To027ByExpansion -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.ComplexQuarticBinomialSquareRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.LogAbs
import OSR.Toolkit.QuarticBinomialSquareRoot
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealQuarticBinomialSquareRoot
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

/-!
# The square root of a quartic binomial over another one, over ℝ and ℂ

The closed form for `b c + a d = 0` holds over ℂ off the cuts of its inverse functions. Over ℝ it holds with a logarithm of an absolute value
in place of the inverse hyperbolic tangent, whose argument the printed rule lets pass `1`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression and leave out the cuts of its inverse functions. -/
def rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm with
  id := rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.int 2)))]
  description := "Antiderivative of the square root of a quartic binomial over a quartic binomial, off the cuts of its inverse functions" }

def rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, ⟨-, -, hm2⟩, a0, b0, c0, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "a" * env "b" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "a" * env "b") ^ (4⁻¹ : ℂ)) ^ 4 = -(env "a" * env "b") := by rw [complex_fourth_root_pow_four]; ring
  have q0 : (-1 * env "a" * env "b") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have K1 := quartic_square_root_varies (ε := 1) (by norm_num) hq a0 q0 (hF.mono fun v hv => hv.1)
  have K2 := quartic_square_root_varies (ε := -1) (by norm_num) hq a0 q0 (hF.mono fun v hv => hv.1)
  rcases he with rfl | rfl
  · refine ⟨?_, K1.2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [K1.1] with v ⟨hu, hv⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, hu, hv, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_self]
  · refine ⟨?_, K2.2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [K2.1] with v ⟨hu, hv⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, hu, hv, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_self]

theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hm2⟩, a0, b0, c0, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "a" * env "b" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "a" * env "b") ^ (4⁻¹ : ℂ)) ^ 4 = -(env "a" * env "b") := by rw [complex_fourth_root_pow_four]; ring
  have q0 : (-1 * env "a" * env "b") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  generalize (-1 * env "a" * env "b") ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, a0, c0, q0, two0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  have hh := hF.self_of_nhds
  have r0 := h1.1.2
  obtain ⟨-, W', hW, e⟩ := complex_sqrt_of_quartic_binomial (hh.1.resolve_right fun h => r0 ((complex_sqrt_eq_zero _).2 h))
  have D := hasDerivAt_quartic_square_root (U := Complex.slitPlane) (V := Complex.slitPlane) (a := a) (b := b) (c := c) (d := d) (by simp [Complex.slitPlane]) (by simp [Complex.slitPlane])
    hasDerivAt_complex_arctan_one_add_one_mul_sq hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq hq (by linear_combination hc) a0 c0 q0 hW r0 (complex_sqrt_sq _) e hh.2
    (by simpa [mul_assoc] using h1.2) (by simpa [mul_assoc] using h2.2)
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, mul_assoc]

/-- At `a = -1`, `b = c = d = 1` the conditions hold, and the integrand is defined near `x = 2`. -/
theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "a" then -1 else 1) c) ∧
      ∀ᶠ v in 𝓝 (2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "a" then -1 else 1) "x" v) rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  constructor
  · norm_num [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_four_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + v ^ 4) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v ^ 4) 2 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (1 + 2 ^ 4 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨.inl h1, h2⟩

/-- The variant leaves something: with `a = -1`, `b = c = d = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The argument of the printed `arctanh` at `a = -1`, `b = c = d = 1` and `x = 2`. -/
private theorem one_le_quartic_square_root_argument : 1 ≤ 10 * (√15)⁻¹ := by
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

/-- The printed rule fails over ℝ at `a = -1`, `b = c = d = 1` and `x = 2`: the integrand is defined there, and the argument of the
printed `arctanh` is `10/√15 > 1`. -/
theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_not_holds_real : ¬rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  have sr (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, sr, Real.rpow_neg_one, Real.rpow_ofNat, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_four_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + v ^ 4) 2 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num))] with v h1
    exact ⟨h1.le, (by positivity : (0 : ℝ) < 1 + v ^ 4).ne'⟩
  · dsimp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr] at h
    change _ * (_ * √_) ^ (-1 : ℝ) < 1 at h
    refine h.not_ge (one_le_quartic_square_root_argument.trans_eq ?_)
    norm_num [Real.rpow_neg_one]

/-- The printed rule fails over ℂ at the same point as over ℝ: the argument of the printed `arctanh` is on its branch cut. -/
theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_not_holds_complex : ¬rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then -1 else 1) 2 (rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_instance_complex .none).1 (rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_ofNat] at h
  have e : 1 - (-1 * -1 * 1 : ℂ) ^ (4⁻¹ : ℂ) * 2 * (-1 + -1 * ((-1 * -1 * 1 : ℂ) ^ (4⁻¹ : ℂ)) ^ 2 * 2 ^ 2) * (-1 * ComplexFunctions.sqrt (-1 + 1 * 2 ^ 4))⁻¹ =
      ((1 - 10 * (√15)⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 + 1 * 2 ^ 4 : ℂ) = ((15 : ℝ) : ℂ) by norm_num, complex_sqrt_ofReal (by norm_num)]
    norm_num
  rw [e, Complex.ofReal_mem_slitPlane] at h
  linarith [one_le_quartic_square_root_argument]

theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "a" then -1 else 1) (by constants_off_cuts [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm]) 2 (rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_instance_complex .none).1 (rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm] at h
  read_rule at h
  replace h := h.2.2.2.2
  simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_ofNat] at h
  have e : 1 - (-1 * -1 * 1 : ℂ) ^ (4⁻¹ : ℂ) * 2 * (-1 + -1 * ((-1 * -1 * 1 : ℂ) ^ (4⁻¹ : ℂ)) ^ 2 * 2 ^ 2) * (-1 * ComplexFunctions.sqrt (-1 + 1 * 2 ^ 4))⁻¹ =
      ((1 - 10 * (√15)⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 + 1 * 2 ^ 4 : ℂ) = ((15 : ℝ) : ℂ) by norm_num, complex_sqrt_ofReal (by norm_num)]
    norm_num
  rw [e, Complex.ofReal_mem_slitPlane] at h
  linarith [one_le_quartic_square_root_argument]

/-- Continue the inverse hyperbolic tangent past `±1` by the logarithm of an absolute value. -/
def rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected : CalculusRule := { rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm with
  id := rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm.id ++ "RealLogarithmCorrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))) (.int (-1)))))))))
  description := "Antiderivative of the square root of a quartic binomial over a quartic binomial, with a real logarithm" }

def rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.heads : List HeadSemantics := []

theorem rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected_holds_real : rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  dsimp only [rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedFormRealLogarithmCorrected, rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have pn : ∀ u, (PowerExtension.realWithHeads E).powDefined u (-1) ↔ ¬u = 0 := fun u => (root_quadratic_readings_real).2.1 u
  have p4 : ∀ u, (PowerExtension.realWithHeads E).powDefined u 4⁻¹ ↔ 0 < u := fun u => (root_quadratic_readings_real).2.2.2.2.2 u
  have toInt : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).toInt? u = intValue? u := fun _ => rfl
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real] at ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, pr, pn, p4, toInt, ar, ad, sq, sr, realWithHeads_lt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
    exists_int_eq_two_iff, exists_int_eq_four_iff, exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, Real.rpow_neg_one, Real.rpow_two, Real.rpow_ofNat, one_mul, true_or, true_and, and_true, or_self] at hc hF ⊢
  obtain ⟨hc, a1, a0, b0, c0, d0⟩ := hc
  have q1 : 0 < -1 * env "a" * env "b" := by linarith
  have q0 := (Real.rpow_pos_of_pos q1 (4⁻¹ : ℝ)).ne'
  have hq : ((-1 * env "a" * env "b") ^ (4⁻¹ : ℝ)) ^ 4 = -(env "a" * env "b") := by rw [← Real.rpow_natCast, ← Real.rpow_mul q1.le]; norm_num
  have near := hF.eventually_nhds.mono fun v hv => (⟨quartic_binomial_pos_of_eventually_nonneg a0 (hv.mono fun u hu => hu.1), hv.self_of_nhds.2⟩ :
    0 < env "a" + env "b" * v ^ 4 ∧ ¬env "c" + env "d" * v ^ 4 = 0)
  have key := fun v (hv : 0 < env "a" + env "b" * v ^ 4 ∧ ¬env "c" + env "d" * v ^ 4 = 0) =>
    real_quartic_square_root hq (by linear_combination hc) a0 c0 q0 hv.1 hv.2
  generalize (-1 * env "a" * env "b") ^ (4⁻¹ : ℝ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2, rfl, near.mono fun v hv => ?_⟩
  obtain ⟨n1, n2, -⟩ := key v hv
  have u0 := hv.1.le
  have w1 := (Real.sqrt_pos.2 hv.1).ne'
  simp only [one_mul, ← mul_assoc] at n1 n2 ⊢
  simp only [q1, u0, n1, n2, a0, c0, q0, w1, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self]

end OSR.Rubi
