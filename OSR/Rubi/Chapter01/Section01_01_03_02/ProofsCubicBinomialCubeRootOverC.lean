module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialCubeRoot
import OSR.Toolkit.ComplexCubicBinomialCubeRootPowers
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# `x` over the two-thirds power of a cubic binomial over ℂ

The closed form of `x/(a + b x³)^(2/3)` holds off the cuts of its logarithm and its inverse tangent where `b^(1/3)` has a value. The printed rule
leaves out negative `b`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of the printed cube root of `b`, and leave out the cuts of the logarithm and the inverse tangent. -/
def rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm with
  id := rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm.conditions ++ [.defined (.pow (.var "b") (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x")) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a cubic binomial, off the cuts of its logarithm and inverse tangent" }

def rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 3 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, -, V2⟩ := cubic_binomial_powers_vary (t := t) complex_sqrt_three_sq q0 a0 hF
  rcases he with rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_cubic_binomial hu).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [hk, r0, w0, hu, not_false_eq_true, true_and, and_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_cubic_binomial hu).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [hk, r0, w0, hu, not_false_eq_true, true_and, and_self]

theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  refine ⟨hC.mono fun v h => ?_, ?_⟩
  · simp only [h.1.2, h.2.2, h.2.1.2, h.1.1.1.2.2, Complex.slitPlane_ne_zero h.2.2, hk, r0, q0, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq, not_false_eq_true, true_and, and_true, or_self, and_self]
  · have h := hC.self_of_nhds
    exact hasDerivAt_complex_cubic_binomial_neg_two_thirds h.2.1.2 complex_sqrt_three_sq hq q0 a0 h.1.2 h.2.2

/-- At `a = b = 1` the conditions of the variant hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun _ => 1) c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun _ => 1) "x" v) rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  constructor
  · simp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane]))] with v h1
    exact ⟨h1, pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = b = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℂ at `a = 1`, `b = -1` and `x = 0`: the integrand is defined there, and the printed `b^(1/3)` is `(-1)^(1/3)`, on
the branch cut. -/
theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm_not_holds_off_all_cuts : ¬rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "b" then -1 else 1) 0 ?_ ?_ fun h => ?_
  · simp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num
  · dsimp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 1 + -1 * v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane]))] with v h1
    exact ⟨h1, pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩
  · dsimp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm] at h
    read_rule at h
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at h
    replace h := h.1.2.1
    norm_num [Complex.slitPlane] at h

/-- At `x = -1/2 + i√3`, take `b = 1` and `a = 1 - x³`. The input binomial is
`1` but the inverse tangent argument in the printed result lies on its cut. -/
theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm_not_holds_complex :
    ¬rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  let R : ℂ := ComplexFunctions.sqrt 3
  have hR : R ^ 2 = 3 := Complex.cpow_ofNat_inv_pow 3 2
  have hn : R ≠ 0 := complex_sqrt_three_ne_zero
  let t : ℂ := -(1 / 2) + Complex.I * R
  let a : ℂ := 1 - t ^ 3
  let env : String → ℂ := fun s => if s = "a" then a else 1
  have ha : a ≠ 0 := by
    have he : a = -(27 / 8) + (9 / 4) * Complex.I * R := by
      dsimp [a, t]
      have hI := Complex.I_sq
      linear_combination ((3 / 2 : ℂ) * Complex.I ^ 2 - Complex.I ^ 3 * R) * hR + (9 / 2 - 3 * Complex.I * R) * hI
    intro h
    have h0 := congrArg Complex.re (he.symm.trans h)
    norm_num [R, complex_sqrt_three, Complex.mul_re, Complex.mul_im] at h0
  have hK : rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm, env, Complex.cpow_neg_one]
  have hh : ∀ᶠ x : ℂ in 𝓝 t, a + x ^ 3 ∈ Complex.slitPlane := by
    apply (show ContinuousAt (fun x : ℂ => a + x^3) t by fun_prop).eventually_mem
    apply Complex.isOpen_slitPlane.mem_nhds
    simp [a]
  have hbase : a + t ^ 3 = 1 := by simp [a]
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK t ?_ ?_ fun h => ?_
  · simp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, ha]
  · dsimp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      three_mem_slitPlane, sq, sr, ac, ad, ln, ld, true_or, true_and, and_true, or_self, env, String.reduceEq, ite_true, ite_false, one_mul]
    filter_upwards [hh] with v hv
    exact ⟨hv, pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv)))⟩
  · dsimp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm] at h
    read_rule at h
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      three_mem_slitPlane, sq, sr, ac, ad, ln, ld, true_or, true_and, and_true, or_self, env,
      String.reduceEq, ite_true, ite_false, one_mul, hbase, Complex.one_cpow, inv_one, mul_one] at h
    have harg : (1 + 2 * t) * R⁻¹ = 2 * Complex.I := by
      dsimp [t]
      field_simp [hn]
      ring
    simp only [← show ComplexFunctions.sqrt 3 = R from rfl] at harg
    rw [harg, mul_pow, Complex.I_sq] at h
    norm_num [Complex.mem_slitPlane_iff] at h

end OSR.Rubi
