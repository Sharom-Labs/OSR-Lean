module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules053To067ByRewriting -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexLinearCubeRootQuadratic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# The reciprocal of a linear binomial and the cube root of a quadratic one over ℂ

The closed form for `b c² = 3 a d²` holds where the printed cube root `(6 b² d²/c²)^(1/3)` has a value, off the cuts of its logarithms and
inverse tangent. The printed rule leaves out coefficients for which that cube root lies on the cut.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of the printed cube root, and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm with
  id := rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.int 2)),
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))),
    (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "c") (.int 2)) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Cube-root antiderivative with b c^2 = 3 a d^2, off the cuts of its logarithms and inverse tangent" }

def rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, c0, d0, a0, b0, -, hm⟩ := hc
  have hk : ((6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" ^ 2 = 6 * env "b" ^ 2 * env "d" ^ 2 := by
    rw [show ((6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 = 6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹ from Complex.cpow_ofNat_inv_pow _ 3]; field_simp
  have k0 : (6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have r0 := complex_sqrt_three_ne_zero
  obtain ⟨V1, V2, V3⟩ := linear_cube_root_varies (t := t) complex_sqrt_three_sq (by linear_combination hc) hk b0 c0 d0 k0 (hF.mono fun v hv => hv.1)
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, ln, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_binomial hu.1).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [c0, hm, k0, r0, w0, hu.1, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_or, true_and, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, ln, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_binomial hu.1).2.1
    read_rule
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, ln, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_binomial hu.1).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [c0, hm, k0, r0, w0, hu.1, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_or, true_and, or_self]

theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, c0, d0, a0, b0, -, hm⟩ := hc
  have hk : ((6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" ^ 2 = 6 * env "b" ^ 2 * env "d" ^ 2 := by
    rw [show ((6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 = 6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹ from Complex.cpow_ofNat_inv_pow _ 3]; field_simp
  have k0 : (6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have r0 := complex_sqrt_three_ne_zero
  generalize (6 * env "b" ^ 2 * env "d" ^ 2 * (env "c" ^ 2)⁻¹) ^ (3⁻¹ : ℂ) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, h2, _, h3⟩ => ?_, ?_⟩
  · simp only [pow_eq_zero_iff two_ne_zero, c0, k0, hm, r0, OfNat.ofNat_ne_zero, h.2.1.2, h.2.2, h1, Complex.slitPlane_ne_zero h2, Complex.slitPlane_ne_zero h3, ne_eq, mul_eq_zero,
      not_false_eq_true, true_and, and_true, or_self]
  · obtain ⟨⟨h, h1⟩, h2, -, h3⟩ := hC.self_of_nhds
    exact hasDerivAt_complex_linear_cube_root complex_sqrt_three_sq (by linear_combination hc) hk b0 c0 d0 k0 h.2.1.2 h1 h2 h3

/-- At `a = c = d = 1`, `b = 3` the conditions hold, and the integrand is defined near `x = 0`. -/
theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "b" then 3 else 1) c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "b" then 3 else 1) "x" v) rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  constructor
  · simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    norm_num [Complex.slitPlane]
  · dsimp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 1 + 3 * v ^ 2) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])), c2.eventually_ne (show (1 + 0 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = c = d = 1`, `b = 3`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℂ at `a = i/3`, `b = i`, `c = d = 1` and `x = 0`: the integrand is defined there, and the printed
`(6 b² d²/c²)^(1/3)` is `(-6)^(1/3)`, on the branch cut. -/
theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then Complex.I * 3⁻¹ else if s = "b" then Complex.I else 1) 0 ?_ ?_ fun h => ?_
  · simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    norm_num [mul_assoc]
    ring
  · dsimp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => Complex.I * 3⁻¹ + Complex.I * v ^ 2) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])), c2.eventually_ne (show (1 + 0 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩
  · dsimp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at h
    replace h := h.1.1.2.1.2
    norm_num [Complex.slitPlane] at h

/-- Take `a = d = 1`, `b = 3`, `c = -1` and `x = 0`. The integrand has a value but
`log(c + d*x)` jumps, and the other two terms of the printed result are continuous. -/
theorem rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 3 else if s = "c" then -1 else 1
  have hK : rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have hc : ∀ c ∈ rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none)
      (PowerExtension.complexWithHeads .none) env c := by
    simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, pr, Complex.cpow_ofNat]
  have c1 : ContinuousAt (fun v : ℂ => 1 + 3 * v ^ 2) 0 := by fun_prop
  have c2 : ContinuousAt (fun v : ℂ => -1 + v) 0 := by fun_prop
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none)
      (PowerExtension.complexWithHeads .none) (Function.update env "x" v) rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm.body := by
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
      c2.eventually_ne (show (-1 + 0 : ℂ) ≠ 0 by norm_num)] with v hv hL
    simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff,
      one_mul, mul_one, true_and, and_true, true_or, env, String.reduceEq, ite_true, ite_false]
    exact ⟨hv, Or.inr (mul_ne_zero hL (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hv))))⟩
  have hcont := (antiderivative_of_constants_off_cuts (r := rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm) (E := .none) rfl h hK hc 0 hF).2.continuousAt
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  simp only [rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm] at hcont
  read_rule at hcont
  norm_num [env, pr, sq, ac, ln, Complex.cpow_ofNat, Complex.cpow_neg_one] at hcont
  let K := (54 : ℂ) ^ (1 / 3 : ℂ)
  let S := ComplexFunctions.sqrt (3 : ℂ)
  let U := fun v : ℂ => (1 + 3 * v ^ 2) ^ (1 / 3 : ℂ)
  let T := fun v : ℂ => S⁻¹ + -(6 * (-1 + -v) * ((U v)⁻¹ * (K⁻¹ * S⁻¹)))
  let V := fun v : ℂ => -3 + -(3 * v) + K * U v
  let C : ℂ := 9 * ((K ^ 2)⁻¹ * (1 / 2))
  have hK0 : K ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hC : C ≠ 0 := by dsimp only [C]; exact mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hK0)) (by norm_num))
  have hK3 : K ^ 3 = 54 := by simpa only [K, one_div] using Complex.cpow_ofNat_inv_pow (54 : ℂ) 3
  let k := (54 : ℝ) ^ (1 / 3 : ℝ)
  have hKr : K = (k : ℂ) := by
    dsimp only [K, k]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 54) (1 / 3 : ℝ)).symm
  have hk3 : k ^ 3 = 54 := by exact_mod_cast hKr ▸ hK3
  have hk : 3 < k := by
    by_contra! hn
    have hk' : k ^ 3 ≤ (3 : ℝ) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hn
    linarith
  have hU0 : U 0 = 1 := by norm_num [U]
  have hcut : (fun v : ℂ => 1 + 3 * v ^ 2) 0 ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hU : ContinuousAt U 0 := by
    have hbase : ContinuousAt (fun u : ℂ => u ^ (1 / 3 : ℂ)) ((fun v : ℂ => 1 + 3 * v ^ 2) 0) :=
      continuousAt_cpow_const hcut
    exact hbase.comp (f := fun v : ℂ => 1 + 3 * v ^ 2) c1
  have hT : ContinuousAt T 0 := by
    have hU0' : U 0 ≠ 0 := by rw [hU0]; norm_num
    unfold T
    fun_prop
  have ht : 1 + T 0 ^ 2 ∈ Complex.slitPlane := by
    let t := (Real.sqrt 3)⁻¹ + -(6 * (-1 : ℝ) * (1 * (k⁻¹ * (Real.sqrt 3)⁻¹)))
    have e : T 0 = (t : ℂ) := by
      simp [T, hU0, S, complex_sqrt_three, hKr, t]
    rw [e, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_mem_slitPlane]
    positivity
  have hV : ContinuousAt V 0 := by unfold V; fun_prop
  have hv : V 0 ∈ Complex.slitPlane := by
    have he : V 0 = ((k - 3 : ℝ) : ℂ) := by push_cast; simp [V, hU0, hKr]; ring
    rw [he, Complex.ofReal_mem_slitPlane]
    linarith
  have hA := (hasDerivAt_arctan_complex ht).continuousAt.comp hT
  have hG := (continuousAt_clog hv).comp hV
  have hrest : ContinuousAt (fun v => -(S * 3 * ComplexFunctions.arctan (T v) * ((K ^ 2)⁻¹)) + C * Complex.log (V v)) 0 := by
    fun_prop
  have hscaled : ContinuousAt (fun v : ℂ => -C * Complex.log (-1 + v)) 0 := by
    convert hcont.sub hrest using 1
    funext v
    dsimp [K, S, T, U, C, V]
    ring
  have hlog : ContinuousAt (fun v : ℂ => Complex.log (-1 + v)) 0 := by
    convert hscaled.const_mul (-C)⁻¹ using 1
    funext v
    rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hC), one_mul]
  have hw : ContinuousAt (fun w : ℂ => w + 1) (-1) := by fun_prop
  have hne : (Real.pi : ℂ) * Complex.I ≠ -((Real.pi : ℂ) * Complex.I) := by
    intro e
    have e' := congrArg Complex.im e
    norm_num [Complex.mul_im] at e'
    linarith [Real.pi_pos]
  refine not_continuousAt_comp_log_of_jump (fun _ l => l) (by fun_prop) hne ?_
  have hh : ContinuousAt (fun v : ℂ => Complex.log (-1 + v)) ((-1 : ℂ) + 1) := by simpa using hlog
  have hh' := hh.comp (f := fun w : ℂ => w + 1) hw
  convert hh' using 1
  funext w
  congr 1
  ring

end OSR.Rubi
