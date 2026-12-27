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
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialCubeRoot
import OSR.Toolkit.ComplexCubicBinomialSquareRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# The reciprocal of a cubic binomial and the cube root of another one over ℂ

The closed form holds where the printed cube root has a value, off the cuts of its logarithms and inverse tangent. The printed rule leaves out
points where an argument lies on a cut.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of the printed cube root, and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm with
  id := rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))),
    (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a cubic binomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, a0, -, c0, d0, -, hk⟩ := hc
  have hq : (((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "b" * env "c" - env "a" * env "d" := by rw [cube_root_quotient_cubed_mul hk]; ring
  have q0 : ((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have r0 := complex_sqrt_three_ne_zero
  obtain ⟨V1, V2, V3⟩ := cubic_binomial_two_thirds_varies (c := env "c") (t := t) complex_sqrt_three_sq q0 a0 d0 (hF.mono fun v hv => hv.1)
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V1⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_cubic_binomial hu.1).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [c0, hk, r0, w0, hu.1, not_false_eq_true, true_or, true_and, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V2⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V3⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_cubic_binomial hu.1).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [c0, hk, r0, w0, hu.1, not_false_eq_true, true_or, true_and, or_self]

theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, a0, -, c0, d0, -, hk⟩ := hc
  have hq : (((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "b" * env "c" - env "a" * env "d" := by rw [cube_root_quotient_cubed_mul hk]; ring
  have q0 : ((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have r0 := complex_sqrt_three_ne_zero
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, h2, _, h3⟩ => ?_, ?_⟩
  · simp only [pow_eq_zero_iff two_ne_zero, c0, hk, r0, q0, OfNat.ofNat_ne_zero, h.1.2.1, h.1.2.2, h1, Complex.slitPlane_ne_zero h2, Complex.slitPlane_ne_zero h3, ne_eq, mul_eq_zero,
      not_false_eq_true, true_and, and_true, or_self]
  · obtain ⟨⟨h, h1⟩, h2, -, h3⟩ := hC.self_of_nhds
    exact hasDerivAt_complex_cubic_binomial_one_third h.1.2.1 complex_sqrt_three_sq hq q0 a0 c0 h1 h2 h3

/-- With `a = c = d = 1`, `b = 2` the conditions of the variant hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "b" then 2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "b" then 2 else 1) "x" v) rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  constructor
  · simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, one_mul, true_or, true_and, and_true, or_self]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 1 + 2 * v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (1 + 0 ^ 3 : ℂ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩

/-- The variant leaves something: with `a = c = d = 1`, `b = 2`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℂ at `a = 2`, `b = c = d = 1` and `x = 0`: the integrand is defined there, and the printed `((b c - a d)/c)^(1/3)` is
`(-1)^(1/3)`, on the branch cut. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then 2 else 1) 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num
  · dsimp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 2 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (1 + 0 ^ 3 : ℂ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.1.1.2.2
    simp only [pr, toInt, Complex.cpow_neg_one, complexWithHeads_powDefined_third_iff, intValue?_eq_some_iff, inv_three_int_or_iff] at h
    norm_num [Complex.slitPlane] at h

/-- At `x = -1/2 + i√3`, set `a = (1 - x³)/(1 + x³)`, `b = 1 + a`, and `c = d = 1`. The first input binomial is
`1` but the inverse tangent argument in the printed result lies on its cut. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm_not_holds_complex :
    ¬rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  let R : ℂ := ComplexFunctions.sqrt 3
  have hR : R ^ 2 = 3 := Complex.cpow_ofNat_inv_pow 3 2
  have hn : R ≠ 0 := complex_sqrt_three_ne_zero
  let t : ℂ := -(1 / 2) + Complex.I * R
  have ht : t ^ 3 = (35 / 8) - (9 / 4) * Complex.I * R := by
    dsimp [t]
    have hI := Complex.I_sq
    linear_combination (-3 / 2 * Complex.I ^ 2 + Complex.I ^ 3 * R) * hR + (-9 / 2 + 3 * Complex.I * R) * hI
  have htRe : (t ^ 3).re = 35 / 8 := by
    rw [ht]
    norm_num [R, complex_sqrt_three, Complex.mul_re, Complex.mul_im]
  have hu : 1 + t ^ 3 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [htRe] at hh
  let a : ℂ := (1 - t ^ 3) / (1 + t ^ 3)
  let env : String → ℂ := fun s => if s = "a" then a else if s = "b" then 1 + a else 1
  have ha : a ≠ 0 := by
    apply div_ne_zero _ hu
    intro h
    have hh := congrArg Complex.re h
    norm_num [htRe] at hh
  have hbase : a + (1 + a) * t ^ 3 = 1 := by
    dsimp [a]
    field_simp [hu]
    ring
  have hb : 1 + a ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero] at hbase
    rw [hbase] at h
    norm_num at h
  have hD : 1 + a + -a = 1 := by ring
  have hK : rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm, env, Complex.cpow_neg_one, hD, Complex.mem_slitPlane_iff]
  have hh : ∀ᶠ x : ℂ in 𝓝 t, a + (1 + a) * x ^ 3 ∈ Complex.slitPlane := by
    apply (show ContinuousAt (fun x : ℂ => a + (1 + a) * x^3) t by fun_prop).eventually_mem
    apply Complex.isOpen_slitPlane.mem_nhds
    simp [hbase]
  have hh' := (show ContinuousAt (fun x : ℂ => 1 + x^3) t by fun_prop).eventually_ne hu
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK t ?_ ?_ fun h => ?_
  · simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, ha, hb, hD]
  · dsimp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      three_mem_slitPlane, sq, sr, ac, ad, ln, ld, true_or, true_and, and_true, or_self, env, String.reduceEq, ite_true, ite_false, one_mul]
    filter_upwards [hh, hh'] with v hv hv'
    exact ⟨hv, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))) hv'⟩
  · dsimp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      three_mem_slitPlane, sq, sr, ac, ad, ln, ld, true_or, true_and, and_true, or_self, env,
      String.reduceEq, ite_true, ite_false, one_mul, hbase, hD, neg_mul, Complex.one_cpow, inv_one, mul_one] at h
    have harg : (1 + 2 * t) * R⁻¹ = 2 * Complex.I := by
      dsimp [t]
      field_simp [hn]
      ring
    simp only [← show ComplexFunctions.sqrt 3 = R from rfl] at harg
    rw [harg, mul_pow, Complex.I_sq] at h
    norm_num [Complex.mem_slitPlane_iff] at h

end OSR.Rubi
