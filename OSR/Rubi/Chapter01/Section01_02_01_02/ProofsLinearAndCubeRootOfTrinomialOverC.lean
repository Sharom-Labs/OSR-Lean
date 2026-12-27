module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules085To088WithPowersOfLinear -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsUnreleasedRules129To130AndVersion4_16Rules119To128 -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubeRootQuadraticTrinomial
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# The reciprocal of a linear binomial and the cube root of a quadratic trinomial over ℂ

The closed forms of `1/((d + e x) (a + b x + c x²)^(1/3))` for `c² d² - b c d e + b² e² = 3 a c e²` hold off the cuts of their logarithms and
inverse tangents. The printed rules leave out the points where only `ln(d + e x)` jumps.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.int 2)),
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))),
    (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a quadratic trinomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate, rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self] at hc hF
  obtain ⟨hc, ⟨-, -, hz⟩, e0, a0, b0, c0⟩ := hc
  simp only [Complex.zero_re] at hz
  have hm : 3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") ∈ Complex.slitPlane := by
    refine .inl ?_
    rw [show 3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") = ((3 : ℝ) : ℂ) * (env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) by push_cast; ring, Complex.re_ofReal_mul]
    linarith
  have h : env "c" ^ 2 * env "d" ^ 2 - env "b" * env "c" * env "d" * env "e" + env "b" ^ 2 * env "e" ^ 2 = 3 * env "a" * env "c" * env "e" ^ 2 := by linear_combination hc
  have hk : ((3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = 1 * (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" - env "b" * env "e")) := by
    rw [show ((3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = 3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") from Complex.cpow_ofNat_inv_pow _ 3]; ring
  have k0 : (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have r0 := complex_sqrt_three_ne_zero
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v + env "c" * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, V2, V3⟩ := linear_cube_root_trinomial_varies (ε := 1) (t := t) (by norm_num) complex_sqrt_three_sq h hk c0 e0 k0 hF
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_trinomial hu).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    simp only [hm, k0, r0, w0, hu, mul_eq_zero, not_false_eq_true, true_and, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_trinomial hu).2.1
    read_rule
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_trinomial hu).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    simp only [hm, k0, r0, w0, hu, mul_eq_zero, not_false_eq_true, true_and, or_self]

theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate, rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hz⟩, e0, a0, b0, c0⟩ := hc
  simp only [Complex.zero_re] at hz
  have hm : 3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") ∈ Complex.slitPlane := by
    refine .inl ?_
    rw [show 3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") = ((3 : ℝ) : ℂ) * (env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) by push_cast; ring, Complex.re_ofReal_mul]
    linarith
  have h : env "c" ^ 2 * env "d" ^ 2 - env "b" * env "c" * env "d" * env "e" + env "b" ^ 2 * env "e" ^ 2 = 3 * env "a" * env "c" * env "e" ^ 2 := by linear_combination hc
  have hk : ((3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = 1 * (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" - env "b" * env "e")) := by
    rw [show ((3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = 3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") from Complex.cpow_ofNat_inv_pow _ 3]; ring
  have k0 : (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have r0 := complex_sqrt_three_ne_zero
  generalize (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  refine ⟨hC.mono fun v h' => ?_, ?_⟩
  · simp only [h'.1.1, h'.1.2, h'.2.2.1.2, Complex.slitPlane_ne_zero h'.2.1, Complex.slitPlane_ne_zero h'.2.2.2, hm, r0, k0, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq,
      not_false_eq_true, true_and, and_true, or_self, and_self]
  · have h' := hC.self_of_nhds
    have D := hasDerivAt_complex_linear_cube_root_trinomial (ε := 1) (by norm_num) complex_sqrt_three_sq h hk c0 k0 h'.2.2.1.2
      (by simpa only [neg_neg, one_mul] using h'.1.2) h'.2.1 (by simpa only [neg_neg, one_mul] using h'.2.2.2)
    simpa only [neg_neg, one_mul] using D

/-- Keep the printed expression and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.int 2)),
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))),
    (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a quadratic trinomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex :=
  fun env hc => rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E env fun c h => hc c (.tail _ h)

theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads], fun E hE =>
    ⟨rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E, fun env hc => (rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts.2 E hE).2 env fun c h => hc c (.tail _ h)⟩⟩

/-- At `a = 1/3`, `b = -1`, `c = e = 1`, `d = 0` the conditions of both rules hold, and the integrand is defined near `x = -1`. -/
theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ,
    (env "a" = 3⁻¹ ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 0 ∧ env "e" = 1) ∧
      (∀ c ∈ rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
        ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine ⟨fun s => if s = "a" then 3⁻¹ else if s = "b" then -1 else if s = "d" then 0 else 1, by simp, ?_, ?_⟩
  · simp only [rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    norm_num
  · dsimp only [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    have c1 : ContinuousAt (fun v : ℂ => 3⁻¹ + -1 * v + v ^ 2) (-1) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 0 + v) (-1) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])), c2.eventually_ne (by norm_num : (0 : ℂ) + -1 ≠ 0)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = 1/3`, `b = -1`, `c = e = 1`, `d = 0`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E env (fun c h => hc c (.tail _ h)) _ hF).exists
  exact ⟨env, s, fun c h => hc c (.tail _ h), hs⟩

/-- The variant leaves something: with `a = 1/3`, `b = -1`, `c = e = 1`, `d = 0`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E env (hc) _ hF).exists
  exact ⟨env, s, hc, hs⟩

/-- At `a = 1/3`, `b = -1`, `c = e = 1`, `d = 0` and `x = -1`, the printed antiderivative has no derivative: `d + e x = -1` is on the cut of its logarithm, and the other terms are
continuous there. -/
theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex : ∃ env : String → ℂ,
    (env "a" = 3⁻¹ ∧ env "b" = -1 ∧ env "c" = 1 ∧ env "d" = 0 ∧ env "e" = 1) ∧
    (∀ c ∈ rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) env c) ∧
    (∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) (Function.update env "x" v) rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.body) ∧
      ∀ D, ¬HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) (Function.update env "x" v) rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.result) D (-1) := by
  obtain ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc, hF⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none
  refine ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc, hF, fun D hG => ?_⟩
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  dsimp only [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm] at hG
  read_rule at hG
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self] at hG
  have h3 : ((3 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h7 : ((7 / 3 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 7 / 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have p3 : 0 < (3 : ℝ) ^ (3⁻¹ : ℝ) := by positivity
  have p7 : 0 < (7 / 3 : ℝ) ^ (3⁻¹ : ℝ) := by positivity
  have ek : (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) = (((3 : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) := by
    rw [eb, ec, ed, ee, show (3 * 1 * 1 ^ 2 * (2 * 1 * 0 + -1 * -1 * 1) : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow (by norm_num)]; norm_num
  have ew : (env "a" + env "b" * -1 + env "c" * (-1) ^ 2) ^ (3⁻¹ : ℂ) = (((7 / 3 : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) := by
    rw [ea, eb, ec, show (3⁻¹ + -1 * -1 + 1 * (-1) ^ 2 : ℂ) = ((7 / 3 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow (by norm_num)]; norm_num
  rw [ek] at hG
  generalize (3 : ℝ) ^ (3⁻¹ : ℝ) = K at *
  generalize (7 / 3 : ℝ) ^ (3⁻¹ : ℝ) = W at *
  refine not_hasDerivAt_complex_linear_cube_root_trinomial (ε := 1) (a := env "a") (b := env "b") (c := env "c") (d := env "d") (e := env "e") (k := K) (s := ComplexFunctions.sqrt 3) (t := -1)
    ((√3)⁻¹ + 1 * 2 * 2 * (√3 * K * W)⁻¹) (2 + -1 * K * W) complex_sqrt_three_ne_zero (by rw [ec]; exact one_ne_zero) (by rw [ee]; exact one_ne_zero)
    (by exact_mod_cast p3.ne') (by rw [ea, eb, ec]; norm_num [Complex.slitPlane]) (by rw [ew, eb, ec, ed, ee, complex_sqrt_three]; push_cast; ring) (by rw [ew, eb, ec, ed, ee]; push_cast; ring) ?_
    (by rw [ed, ee]; norm_num) (by rw [ed, ee]; norm_num) (by simpa only [neg_neg, one_mul] using hG)
  have hp : (K * W) ^ 3 = 7 := by rw [mul_pow, h3, h7]; norm_num
  by_contra hn
  have h2 : 2 ≤ K * W := by linarith
  have := pow_le_pow_left₀ (by norm_num) h2 3
  linarith

/-- The printed rule fails over ℂ at `a = 1/3`, `b = -1`, `c = e = 1`, `d = 0` and `x = -1`: the integrand is defined there, and the printed antiderivative jumps across the cut of
`ln(d + e x)`, because no other term jumps there. -/
theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_off_all_cuts : ¬rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsOffAllCuts .complex := fun h => by
  obtain ⟨env, -, hc, hF, hG⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  exact hG _ (h env (fun c h => hc c (.tail _ h)) (-1) hF).2

/-- The printed rule fails over ℂ at `a = 1/3`, `b = -1`, `c = e = 1`, `d = 0` and `x = -1`: the integrand is defined there, and the printed antiderivative jumps across the cut of
`ln(d + e x)`, because no other term jumps there. -/
theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_off_all_cuts : ¬rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsOffAllCuts .complex := fun h => by
  obtain ⟨env, -, hc, hF, hG⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  exact hG _ (h env hc (-1) hF).2

/-- Keep the printed expression and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-3)) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.int 2)),
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))),
    (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-3)) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a quadratic trinomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate, rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self] at hc hF
  obtain ⟨hc, ⟨-, -, hz⟩, e0, a0, b0, c0⟩ := hc
  simp only [Complex.zero_re] at hz
  have hm : -3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") ∈ Complex.slitPlane := by
    refine .inl ?_
    rw [show -3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") = ((-3 : ℝ) : ℂ) * (env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) by push_cast; ring, Complex.re_ofReal_mul]
    linarith
  have h : env "c" ^ 2 * env "d" ^ 2 - env "b" * env "c" * env "d" * env "e" + env "b" ^ 2 * env "e" ^ 2 = 3 * env "a" * env "c" * env "e" ^ 2 := by linear_combination hc
  have hk : ((-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = (-1) * (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" - env "b" * env "e")) := by
    rw [show ((-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = -3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") from Complex.cpow_ofNat_inv_pow _ 3]; ring
  have k0 : (-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have r0 := complex_sqrt_three_ne_zero
  replace hF : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v + env "c" * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => hv.1
  obtain ⟨V1, V2, V3⟩ := linear_cube_root_trinomial_varies (ε := (-1)) (t := t) (by norm_num) complex_sqrt_three_sq h hk c0 e0 k0 hF
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_trinomial hu).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    simp only [hm, k0, r0, w0, hu, mul_eq_zero, not_false_eq_true, true_and, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_trinomial hu).2.1
    read_rule
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_quadratic_trinomial hu).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    simp only [hm, k0, r0, w0, hu, mul_eq_zero, not_false_eq_true, true_and, or_self]

theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate, rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hz⟩, e0, a0, b0, c0⟩ := hc
  simp only [Complex.zero_re] at hz
  have hm : -3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") ∈ Complex.slitPlane := by
    refine .inl ?_
    rw [show -3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") = ((-3 : ℝ) : ℂ) * (env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) by push_cast; ring, Complex.re_ofReal_mul]
    linarith
  have h : env "c" ^ 2 * env "d" ^ 2 - env "b" * env "c" * env "d" * env "e" + env "b" ^ 2 * env "e" ^ 2 = 3 * env "a" * env "c" * env "e" ^ 2 := by linear_combination hc
  have hk : ((-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = (-1) * (3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" - env "b" * env "e")) := by
    rw [show ((-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ)) ^ 3 = -3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e") from Complex.cpow_ofNat_inv_pow _ 3]; ring
  have k0 : (-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have r0 := complex_sqrt_three_ne_zero
  generalize (-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  refine ⟨hC.mono fun v h' => ?_, ?_⟩
  · simp only [h'.1.1, h'.1.2, h'.2.2.1.2, Complex.slitPlane_ne_zero h'.2.1, Complex.slitPlane_ne_zero h'.2.2.2, hm, r0, k0, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq,
      not_false_eq_true, true_and, and_true, or_self, and_self]
  · have h' := hC.self_of_nhds
    have D := hasDerivAt_complex_linear_cube_root_trinomial (ε := (-1)) (by norm_num) complex_sqrt_three_sq h hk c0 k0 h'.2.2.1.2
      (by simpa only [neg_neg, one_mul] using h'.1.2) h'.2.1 (by simpa only [neg_neg, one_mul] using h'.2.2.2)
    simpa only [neg_neg, one_mul] using D

/-- Keep the printed expression and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm with
  id := rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-3)) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.int 2)),
    (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))),
    (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-3)) (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the cube root of a quadratic trinomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex :=
  fun env hc => rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E env fun c h => hc c (.tail _ h)

theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.heads], fun E hE =>
    ⟨rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E, fun env hc => (rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts.2 E hE).2 env fun c h => hc c (.tail _ h)⟩⟩

/-- At `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0` the conditions of both rules hold, and the integrand is defined near `x = -1`. -/
theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) : ∃ env : String → ℂ,
    (env "a" = 3⁻¹ ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 0 ∧ env "e" = 1) ∧
      (∀ c ∈ rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
        ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  refine ⟨fun s => if s = "a" then 3⁻¹ else if s = "b" then 1 else if s = "d" then 0 else 1, by simp, ?_, ?_⟩
  · simp only [rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    norm_num
  · dsimp only [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self]
    have c1 : ContinuousAt (fun v : ℂ => 3⁻¹ + v + v ^ 2) (-1) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 0 + v) (-1) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])), c2.eventually_ne (by norm_num : (0 : ℂ) + -1 ≠ 0)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E env (fun c h => hc c (.tail _ h)) _ hF).exists
  exact ⟨env, s, fun c h => hc c (.tail _ h), hs⟩

/-- The variant leaves something: with `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨env, -, hc, hF⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_thin E env (hc) _ hF).exists
  exact ⟨env, s, hc, hs⟩

/-- At `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0` and `x = -1`, the printed antiderivative has no derivative: `d + e x = -1` is on the cut of its logarithm, and the other terms are
continuous there. -/
theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex : ∃ env : String → ℂ,
    (env "a" = 3⁻¹ ∧ env "b" = 1 ∧ env "c" = 1 ∧ env "d" = 0 ∧ env "e" = 1) ∧
    (∀ c ∈ rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) env c) ∧
    (∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) (Function.update env "x" v) rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.body) ∧
      ∀ D, ¬HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) (Function.update env "x" v) rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.result) D (-1) := by
  obtain ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc, hF⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none
  refine ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc, hF, fun D hG => ?_⟩
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  dsimp only [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm] at hG
  read_rule at hG
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and, and_true,
    or_self] at hG
  have h3 : ((3 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h7 : ((1 / 3 : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = 1 / 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have p3 : 0 < (3 : ℝ) ^ (3⁻¹ : ℝ) := by positivity
  have p7 : 0 < (1 / 3 : ℝ) ^ (3⁻¹ : ℝ) := by positivity
  have ek : (-3 * env "c" * env "e" ^ 2 * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ^ (3⁻¹ : ℂ) = (((3 : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) := by
    rw [eb, ec, ed, ee, show (-3 * 1 * 1 ^ 2 * (2 * 1 * 0 + -1 * 1 * 1) : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow (by norm_num)]; norm_num
  have ew : (env "a" + env "b" * -1 + env "c" * (-1) ^ 2) ^ (3⁻¹ : ℂ) = (((1 / 3 : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) := by
    rw [ea, eb, ec, show (3⁻¹ + 1 * -1 + 1 * (-1) ^ 2 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow (by norm_num)]; norm_num
  rw [ek] at hG
  generalize (3 : ℝ) ^ (3⁻¹ : ℝ) = K at *
  generalize (1 / 3 : ℝ) ^ (3⁻¹ : ℝ) = W at *
  refine not_hasDerivAt_complex_linear_cube_root_trinomial (ε := (-1)) (a := env "a") (b := env "b") (c := env "c") (d := env "d") (e := env "e") (k := K) (s := ComplexFunctions.sqrt 3) (t := -1)
    ((√3)⁻¹ + (-1) * 2 * 0 * (√3 * K * W)⁻¹) (0 + -(-1) * K * W) complex_sqrt_three_ne_zero (by rw [ec]; exact one_ne_zero) (by rw [ee]; exact one_ne_zero)
    (by exact_mod_cast p3.ne') (by rw [ea, eb, ec]; norm_num [Complex.slitPlane]) (by rw [ew, eb, ec, ed, ee, complex_sqrt_three]; push_cast; ring) (by rw [ew, eb, ec, ed, ee]; push_cast; ring) ?_
    (by rw [ed, ee]; norm_num) (by rw [ed, ee]; norm_num) (by simpa only [neg_neg, one_mul] using hG)
  nlinarith [mul_pos p3 p7]

/-- The printed rule fails over ℂ at `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0` and `x = -1`: the integrand is defined there, and the printed antiderivative jumps across the cut of
`ln(d + e x)`, because no other term jumps there. -/
theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_off_all_cuts : ¬rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsOffAllCuts .complex := fun h => by
  obtain ⟨env, -, hc, hF, hG⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  exact hG _ (h env (fun c h => hc c (.tail _ h)) (-1) hF).2

/-- The printed rule fails over ℂ at `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0` and `x = -1`: the integrand is defined there, and the printed antiderivative jumps across the cut of
`ln(d + e x)`, because no other term jumps there. -/
theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_off_all_cuts : ¬rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsOffAllCuts .complex := fun h => by
  obtain ⟨env, -, hc, hF, hG⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  exact hG _ (h env hc (-1) hF).2

/-- At `a = 1/3`, `b = −1`, `c = e = 1`, `d = 0` and `x = -1`,
the varying logarithm jumps at `-1` even with principal complex constants. -/
theorem rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_complex :
    ¬rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsForAllExponents .complex := by
  intro h
  obtain ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc₀, hF, hG⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  have hK : rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, ea, eb, ec, ed, ee, Complex.cpow_ofNat,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] <;> norm_num
  exact hG _ (h.antiderivative_at rfl env hK (fun c hc => hc₀ c (.tail _ hc)) (-1) hF).2

/-- At `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0` and `x = -1`,
the varying logarithm jumps at `-1` even with principal complex constants. -/
theorem rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_complex :
    ¬rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsForAllExponents .complex := by
  intro h
  obtain ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc₀, hF, hG⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  have hK : rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, ea, eb, ec, ed, ee, Complex.cpow_ofNat,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] <;> norm_num
  exact hG _ (h.antiderivative_at rfl env hK (fun c hc => hc₀ c (.tail _ hc)) (-1) hF).2

/-- At `a = 1/3`, `b = −1`, `c = e = 1`, `d = 0` and `x = -1`,
the varying logarithm jumps at `-1` even with principal complex constants. -/
theorem rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_complex :
    ¬rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsForAllExponents .complex := by
  intro h
  obtain ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc₀, hF, hG⟩ := rubi01_02_01_02Rule083OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  have hK : rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, ea, eb, ec, ed, ee, Complex.cpow_ofNat,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] <;> norm_num
  exact hG _ (h.antiderivative_at rfl env hK (hc₀) (-1) hF).2

/-- At `a = 1/3`, `b = 1`, `c = e = 1`, `d = 0` and `x = -1`,
the varying logarithm jumps at `-1` even with principal complex constants. -/
theorem rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_not_holds_complex :
    ¬rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.HoldsForAllExponents .complex := by
  intro h
  obtain ⟨env, ⟨ea, eb, ec, ed, ee⟩, hc₀, hF, hG⟩ := rubi01_02_01_02Rule084OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_jumps_complex
  have hK : rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm, ea, eb, ec, ed, ee, Complex.cpow_ofNat,
      Complex.cpow_neg_one, Complex.mem_slitPlane_iff, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] <;> norm_num
  exact hG _ (h.antiderivative_at rfl env hK (hc₀) (-1) hF).2

end OSR.Rubi
