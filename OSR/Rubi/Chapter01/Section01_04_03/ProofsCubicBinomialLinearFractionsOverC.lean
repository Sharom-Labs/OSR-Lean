module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To031WithSqrtOfSumWithSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules054To063OfSumOfXPowerAndSqrtBinomial -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialLinearFractions
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# Linear fractions over cube roots of cubic binomials over ℂ

The closed forms of `1/((c + d x) (a + b x³)^(1/3))` for `b c³ + a d³ = 0`, and of `(e + f x)/((c + d x) (a + b x³)^(1/3))` for `d e + c f = 0` and
`1/((c + d x) (a + b x³)^(2/3))` for `2 b c³ = a d³`, hold off the cuts of their logarithms and inverse tangents where `b^(1/3)` has a value. The
printed rules leave out negative `b`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of the printed cube root of `b`, and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm with
  id := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.conditions ++ [.defined (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))),
    (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a cubic binomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, c0, d0, a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have hk2 : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := Complex.cpow_ofNat_inv_pow _ 3
  have k0 : (2 : ℂ) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  have h : env "b" * env "c" ^ 3 + env "a" * env "d" ^ 3 = 0 := by linear_combination hc
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 3 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, V2, V3⟩ := linear_reciprocal_cubic_root_varies hF complex_sqrt_three_sq hq hk2 h q0 a0 c0 d0
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]

theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, c0, d0, a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have hk2 : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := Complex.cpow_ofNat_inv_pow _ 3
  have k0 : (2 : ℂ) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  have h : env "b" * env "c" ^ 3 + env "a" * env "d" ^ 3 = 0 := by linear_combination hc
  refine ⟨hC.mono fun v h' => ?_, ?_⟩
  · have p4 (p : ℂ) : (PowerExtension.complexWithHeads E).powDefined 2 p := .inl two_mem_slitPlane
    have hu := h'.2.2.1.2
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [two_cpow_four_thirds_and_seven_thirds.1, two_cpow_four_thirds_and_seven_thirds.2, p4, h'.1.2, Complex.slitPlane_ne_zero h'.2.1, Complex.slitPlane_ne_zero h'.2.2.2,
      k0, q0, r0, d0, c0, w0, hk, hu, OfNat.ofNat_ne_zero, mul_eq_zero, ne_eq, not_false_eq_true, or_true, true_or, true_and, and_true, or_self, and_self]
  · have h' := hC.self_of_nhds
    have D := hasDerivAt_complex_linear_reciprocal_cubic_root h'.2.2.1.2 complex_sqrt_three_sq hq hk2 h q0 c0 d0 h'.1.2 h'.2.1 h'.2.2.2
    simpa only [two_cpow_four_thirds_and_seven_thirds.1, two_cpow_four_thirds_and_seven_thirds.2] using D

open OSR.Calculus in
/-- `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.withConstantsOffCut with id := "integration.rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads

theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads]) rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

/-- At `a = -1`, `b = 1`, `c = 1`, `d = 1` the conditions of the variant hold, and the integrand is defined near `x = 2`. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ, (env "a" = -1 ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 1) ∧
    (∀ c ∈ rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  obtain ⟨env, ea, eb, ec, ed⟩ : ∃ env : String → ℂ, env "a" = -1 ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 1 :=
    ⟨fun s => if s = "a" then -1 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else 0, by simp⟩
  refine ⟨env, ⟨ea, eb, ec, ed⟩, ?_, ?_⟩
  · simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [ea, eb, ec, ed]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => env "a" + env "b" * v ^ 3) (2) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => env "c" + env "d" * v) (2) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [ea, eb]; norm_num [Complex.slitPlane])), c2.eventually_ne (show env "c" + env "d" * (2) ≠ 0 by rw [ec, ed]; norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = -1`, `b = 1`, `c = 1`, `d = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E env hc _ hF).exists
  exact ⟨env, s, hc, hs⟩

/-- At `a = 1`, `b = -1`, `c = 1`, `d = 1` the conditions of the printed rule hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ, (env "a" = 1 ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 1) ∧
    (∀ c ∈ rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  obtain ⟨env, ea, eb, ec, ed⟩ : ∃ env : String → ℂ, env "a" = 1 ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 1 :=
    ⟨fun s => if s = "a" then 1 else if s = "b" then -1 else if s = "c" then 1 else if s = "d" then 1 else 0, by simp⟩
  refine ⟨env, ⟨ea, eb, ec, ed⟩, ?_, ?_⟩
  · simp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [ea, eb, ec, ed]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => env "a" + env "b" * v ^ 3) (0) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => env "c" + env "d" * v) (0) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [ea, eb]; norm_num [Complex.slitPlane])), c2.eventually_ne (show env "c" + env "d" * (0) ≠ 0 by rw [ec, ed]; norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The printed rule fails over ℂ at `a = 1`, `b = -1`, `c = 1`, `d = 1` and `x = 0`: the integrand is defined there, and the printed `b^(1/3)` is `(-1)^(1/3)`,
on the branch cut. -/
theorem rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨env, ⟨-, eb, -⟩, hc, hF⟩ := rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_instance_complex .none
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) env _ hc hF fun h => ?_
  dsimp only [rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm] at h
  read_rule at h
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at h
  replace h := h.1.1.1.1.1
  rw [eb] at h
  norm_num [Complex.slitPlane] at h

/-- Keep the printed expression, ask for a value of the printed cube root of `b`, and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm with
  id := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.conditions ++ [.defined (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))),
    (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a cubic binomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he' => ?_
  simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he'
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨he, hc, e0, f0, c0, d0, a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have h : 2 * env "b" * env "c" ^ 3 = env "a" * env "d" ^ 3 := by linear_combination hc
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 3 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, V2, V3, V4, V5⟩ := linear_quotient_cubic_root_varies hF complex_sqrt_three_sq hq h q0 a0 c0 d0
  rcases he' with rfl | rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]

theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨he, hc, e0, f0, c0, d0, a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have h : 2 * env "b" * env "c" ^ 3 = env "a" * env "d" ^ 3 := by linear_combination hc
  refine ⟨hC.mono fun v h' => ?_, ?_⟩
  · have hu := h'.2.2.1.2
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [h'.1.2, Complex.slitPlane_ne_zero h'.2.1, Complex.slitPlane_ne_zero h'.2.2.2,
      q0, r0, d0, c0, w0, hk, hu, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq, not_false_eq_true, or_true, true_or, true_and, and_true, or_self, and_self]
  · have h' := hC.self_of_nhds
    exact hasDerivAt_complex_linear_quotient_cubic_root h'.2.2.1.2 complex_sqrt_three_sq hq h (by linear_combination he) q0 c0 d0 h'.1.2 h'.2.1 h'.2.2.2

open OSR.Calculus in
/-- `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.withConstantsOffCut with id := "integration.rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads

theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads]) rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

/-- At `a = 2`, `b = 1`, `c = 1`, `d = 1`, `e = -1`, `f = 1` the conditions of the variant hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ, (env "a" = 2 ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 1 ∧ env "e" = -1 ∧ env "f" = 1) ∧
    (∀ c ∈ rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  obtain ⟨env, ea, eb, ec, ed, ee, ef⟩ : ∃ env : String → ℂ, env "a" = 2 ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 1 ∧ env "e" = -1 ∧ env "f" = 1 :=
    ⟨fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then -1 else if s = "f" then 1 else 0, by simp⟩
  refine ⟨env, ⟨ea, eb, ec, ed, ee, ef⟩, ?_, ?_⟩
  · simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [ea, eb, ec, ed, ee, ef]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => env "a" + env "b" * v ^ 3) (0) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => env "c" + env "d" * v) (0) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [ea, eb]; norm_num [Complex.slitPlane])), c2.eventually_ne (show env "c" + env "d" * (0) ≠ 0 by rw [ec, ed]; norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = 2`, `b = 1`, `c = 1`, `d = 1`, `e = -1`, `f = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E env hc _ hF).exists
  exact ⟨env, s, hc, hs⟩

/-- At `a = -2`, `b = -1`, `c = 1`, `d = 1`, `e = -1`, `f = 1` the conditions of the printed rule hold, and the integrand is defined near `x = -2`. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ, (env "a" = -2 ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 1 ∧ env "e" = -1 ∧ env "f" = 1) ∧
    (∀ c ∈ rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (-2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  obtain ⟨env, ea, eb, ec, ed, ee, ef⟩ : ∃ env : String → ℂ, env "a" = -2 ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 1 ∧ env "e" = -1 ∧ env "f" = 1 :=
    ⟨fun s => if s = "a" then -2 else if s = "b" then -1 else if s = "c" then 1 else if s = "d" then 1 else if s = "e" then -1 else if s = "f" then 1 else 0, by simp⟩
  refine ⟨env, ⟨ea, eb, ec, ed, ee, ef⟩, ?_, ?_⟩
  · simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [ea, eb, ec, ed, ee, ef]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => env "a" + env "b" * v ^ 3) (-2) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => env "c" + env "d" * v) (-2) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [ea, eb]; norm_num [Complex.slitPlane])), c2.eventually_ne (show env "c" + env "d" * (-2) ≠ 0 by rw [ec, ed]; norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The printed rule fails over ℂ at `a = -2`, `b = -1`, `c = 1`, `d = 1`, `e = -1`, `f = 1` and `x = -2`: the integrand is defined there, and the printed `b^(1/3)` is `(-1)^(1/3)`,
on the branch cut. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨env, ⟨-, eb, -⟩, hc, hF⟩ := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_instance_complex .none
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) env _ hc hF fun h => ?_
  dsimp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm] at h
  read_rule at h
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at h
  replace h := h.1.1.1.1.1
  rw [eb] at h
  norm_num [Complex.slitPlane] at h

/-- Keep the printed expression, ask for a value of the printed cube root of `b`, and leave out the cuts of the logarithms and the inverse tangents. -/
def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm with
  id := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.conditions ++ [.defined (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))),
    (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x")) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))),
    (.app2 .add (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a cubic binomial, off the cuts of its logarithms and inverse tangents" }

def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.body rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, c0, d0, a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have h : 2 * env "b" * env "c" ^ 3 = env "a" * env "d" ^ 3 := by linear_combination hc
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 3 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, V2, V3, V4, V5⟩ := linear_quotient_cubic_root_varies hF complex_sqrt_three_sq hq h q0 a0 c0 d0
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, V4.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
  · refine ⟨?_, V5.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [q0, r0, d0, w0, hk, hu, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]

theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, c0, d0, a0, b0, hk⟩ := hc
  have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
  have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have r0 := complex_sqrt_three_ne_zero
  have h : 2 * env "b" * env "c" ^ 3 = env "a" * env "d" ^ 3 := by linear_combination hc
  refine ⟨hC.mono fun v h' => ?_, ?_⟩
  · have hu := h'.2.2.2.1.1.2
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [h'.1.2, h'.2.1.2, Complex.slitPlane_ne_zero h'.2.2.1, Complex.slitPlane_ne_zero h'.2.2.2.1.2, Complex.slitPlane_ne_zero h'.2.2.2.2.2,
      q0, r0, d0, c0, w0, hk, hu, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq, not_false_eq_true, or_true, true_or, true_and, and_true, or_self, and_self]
  · have h' := hC.self_of_nhds
    exact hasDerivAt_complex_linear_reciprocal_cubic_two_thirds h'.2.2.2.1.1.2 complex_sqrt_three_sq hq h q0 c0 d0 h'.1.2 h'.2.1.2 h'.2.2.1 h'.2.2.2.1.2 h'.2.2.2.2.2

open OSR.Calculus in
/-- `rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.withConstantsOffCut with id := "integration.rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads

theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.heads]) rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

/-- At `a = 2`, `b = 1`, `c = 1`, `d = 1` the conditions of the variant hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ, (env "a" = 2 ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 1) ∧
    (∀ c ∈ rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  obtain ⟨env, ea, eb, ec, ed⟩ : ∃ env : String → ℂ, env "a" = 2 ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 1 :=
    ⟨fun s => if s = "a" then 2 else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 1 else 0, by simp⟩
  refine ⟨env, ⟨ea, eb, ec, ed⟩, ?_, ?_⟩
  · simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [ea, eb, ec, ed]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => env "a" + env "b" * v ^ 3) (0) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => env "c" + env "d" * v) (0) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [ea, eb]; norm_num [Complex.slitPlane])), c2.eventually_ne (show env "c" + env "d" * (0) ≠ 0 by rw [ec, ed]; norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))))⟩

/-- The variant leaves something: with `a = 2`, `b = 1`, `c = 1`, `d = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.body rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate_thin E env hc _ hF).exists
  exact ⟨env, s, hc, hs⟩

/-- At `a = -2`, `b = -1`, `c = 1`, `d = 1` the conditions of the printed rule hold, and the integrand is defined near `x = -2`. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ, (env "a" = -2 ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 1) ∧
    (∀ c ∈ rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (-2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  obtain ⟨env, ea, eb, ec, ed⟩ : ∃ env : String → ℂ, env "a" = -2 ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 1 :=
    ⟨fun s => if s = "a" then -2 else if s = "b" then -1 else if s = "c" then 1 else if s = "d" then 1 else 0, by simp⟩
  refine ⟨env, ⟨ea, eb, ec, ed⟩, ?_, ?_⟩
  · simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    simp only [ea, eb, ec, ed]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => env "a" + env "b" * v ^ 3) (-2) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => env "c" + env "d" * v) (-2) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [ea, eb]; norm_num [Complex.slitPlane])), c2.eventually_ne (show env "c" + env "d" * (-2) ≠ 0 by rw [ec, ed]; norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (pow_ne_zero 2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))))⟩

/-- The printed rule fails over ℂ at `a = -2`, `b = -1`, `c = 1`, `d = 1` and `x = -2`: the integrand is defined there, and the printed `b^(1/3)` is `(-1)^(1/3)`,
on the branch cut. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm_not_holds_off_all_cuts : ¬rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨env, ⟨-, eb, -⟩, hc, hF⟩ := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm_instance_complex .none
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) env _ hc hF fun h => ?_
  dsimp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm] at h
  read_rule at h
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at h
  replace h := h.1.1.1.1.1.1
  rw [eb] at h
  norm_num [Complex.slitPlane] at h

end OSR.Rubi
