module

public import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.CubicSquareRootLogarithms
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialSquareRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

/-!
# `x/((a + b x³) √(c + d x³))` with `a d = 4 b c` over ℂ

The printed closed forms for `c > 0` and `c < 0` hold off the cuts of their inverse tangents.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

def cubicSquareRootFourPositivePrintedForm : Expr := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1)))))

def cubicSquareRootFourPositivePrintedConditions : List Condition := cubicSquareRootFourPositiveConditions ++ [.defined (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))]

def cubicSquareRootFourPositiveCuts : List Expr := [.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2)))]

theorem cubic_square_root_four_positive_printed_form_cuts_are_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cubicSquareRootFourPositivePrintedConditions cubicSquareRootFourIntegrand cubicSquareRootFourPositiveCuts := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [cubicSquareRootFourPositivePrintedConditions, cubicSquareRootFourPositiveConditions, cubicSquareRootFourIntegrand, cubicSquareRootFourPositivePrintedForm, cubicSquareRootFourPositiveCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ha, ⟨-, -, hm2⟩, -, b0, d0, c0, hk⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : env "c" ∈ Complex.slitPlane := .inl hm2
  have hκ : ((env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "d" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  obtain ⟨hβ, β0⟩ := complex_cube_root_two
  have hs : ComplexFunctions.sqrt (env "c") ^ 2 = 1 * env "c" := by rw [complex_sqrt_sq]; ring
  have r0 := complex_sqrt_three_ne_zero
  have s0 : ComplexFunctions.sqrt (env "c") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  obtain ⟨V1, V2, V3, V4⟩ := cubic_square_root_four_varies (ε := 1) (t := t) (by norm_num) hβ complex_sqrt_three_sq hs hκ c0 κ0
    (hF.mono fun v hv => hv.1.resolve_right fun h => hv.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
  rcases he with rfl | rfl | rfl | rfl
  on_goal 1 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V1⟩
  on_goal 2 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V2⟩
  on_goal 3 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V3⟩
  on_goal 4 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V4⟩
  all_goals
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := right_ne_zero_of_mul hu.2
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hcs, c0, hk, r0, s0, w0, hu.1, mul_eq_zero, not_false_eq_true, true_or, true_and, or_self]

theorem cubic_square_root_four_positive_printed_form_holds_away_from_branch_cuts {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootFourIntegrand)
    (hr : r.result = cubicSquareRootFourPositivePrintedForm) (hc : r.conditions = cubicSquareRootFourPositivePrintedConditions) (he : r.excluded = []) (ho : r.offCutComplex = cubicSquareRootFourPositiveCuts) :
    r.HoldsForAllExponentsWithHeads [] .complex := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [cubicSquareRootFourPositiveCuts]) (by simp [AllHeadsHaveMeaning])
    cubic_square_root_four_positive_printed_form_cuts_are_thin fun E env hc t hF hC => ?_
  simp only [cubicSquareRootFourPositivePrintedConditions, cubicSquareRootFourPositiveConditions, cubicSquareRootFourIntegrand, cubicSquareRootFourPositivePrintedForm, cubicSquareRootFourPositiveCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, ha, ⟨-, -, hm2⟩, -, b0, d0, c0, hk⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : env "c" ∈ Complex.slitPlane := .inl hm2
  have hκ : ((env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "d" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  obtain ⟨hβ, β0⟩ := complex_cube_root_two
  have hs : ComplexFunctions.sqrt (env "c") ^ 2 = 1 * env "c" := by rw [complex_sqrt_sq]; ring
  have r0 := complex_sqrt_three_ne_zero
  have s0 : ComplexFunctions.sqrt (env "c") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, ⟨_, h2⟩, ⟨h', h3⟩, _, h4⟩ => ?_, ?_⟩
  · have w0 := h'.2.2
    simp only [cpow_two_thirds, pow_eq_zero_iff (two_ne_zero), hcs, c0, b0, hk, r0, s0, β0, OfNat.ofNat_ne_zero, w0, h.1, h1, h2, h3, h4, fd _ h1, fd _ h4, mul_eq_zero, not_false_eq_true, true_or,
      true_and, and_true, or_self]
  · obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, -, h4⟩ := hC.self_of_nhds
    have hu := hF.self_of_nhds
    have D := hasDerivAt_principal_cubic_square_root_four (ε := 1) (a := env "a") hasDerivAt_complex_arctan_one_add_one_mul_sq (by simpa using hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq) (by norm_num) hβ
      complex_sqrt_three_sq hs hκ b0 c0 (by linear_combination ha) (hu.1.resolve_right fun h => hu.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [cpow_two_thirds]
    ring

def cubicSquareRootFourNegativePrintedForm : Expr := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.int 3) (.int 2))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))))

def cubicSquareRootFourNegativePrintedConditions : List Condition := cubicSquareRootFourNegativeConditions ++ [.defined (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))]

def cubicSquareRootFourNegativeCuts : List Expr := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2))]

theorem cubic_square_root_four_negative_printed_form_cuts_are_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cubicSquareRootFourNegativePrintedConditions cubicSquareRootFourIntegrand cubicSquareRootFourNegativeCuts := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [cubicSquareRootFourNegativePrintedConditions, cubicSquareRootFourNegativeConditions, cubicSquareRootFourIntegrand, cubicSquareRootFourNegativePrintedForm, cubicSquareRootFourNegativeCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ha, ⟨-, -, hm2⟩, -, b0, d0, c0, hk⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : -1 * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  have hκ : ((env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "d" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  obtain ⟨hβ, β0⟩ := complex_cube_root_two
  have hs : ComplexFunctions.sqrt (-1 * env "c") ^ 2 = -1 * env "c" := by rw [complex_sqrt_sq]
  have r0 := complex_sqrt_three_ne_zero
  have s0 : ComplexFunctions.sqrt (-1 * env "c") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  obtain ⟨V1, V2, V3, V4⟩ := cubic_square_root_four_varies (ε := -1) (t := t) (by norm_num) hβ complex_sqrt_three_sq hs hκ c0 κ0
    (hF.mono fun v hv => hv.1.resolve_right fun h => hv.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
  rcases he with rfl | rfl | rfl | rfl
  on_goal 1 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V1⟩
  on_goal 2 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V2⟩
  on_goal 3 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V3⟩
  on_goal 4 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V4⟩
  all_goals
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := right_ne_zero_of_mul hu.2
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [hcs, c0, hk, r0, s0, w0, hu.1, mul_eq_zero, not_false_eq_true, true_or, true_and, or_self]

theorem cubic_square_root_four_negative_printed_form_holds_away_from_branch_cuts {r : CalculusRule} (hs : r.shape = .antideriv) (hx : r.x = "x") (hb : r.body = cubicSquareRootFourIntegrand)
    (hr : r.result = cubicSquareRootFourNegativePrintedForm) (hc : r.conditions = cubicSquareRootFourNegativePrintedConditions) (he : r.excluded = []) (ho : r.offCutComplex = cubicSquareRootFourNegativeCuts) :
    r.HoldsForAllExponentsWithHeads [] .complex := by
  cases r
  dsimp only at hs hx hb hr hc he ho
  subst hs hx hb hr hc he ho
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [cubicSquareRootFourNegativeCuts]) (by simp [AllHeadsHaveMeaning])
    cubic_square_root_four_negative_printed_form_cuts_are_thin fun E env hc t hF hC => ?_
  simp only [cubicSquareRootFourNegativePrintedConditions, cubicSquareRootFourNegativeConditions, cubicSquareRootFourIntegrand, cubicSquareRootFourNegativePrintedForm, cubicSquareRootFourNegativeCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, ha, ⟨-, -, hm2⟩, -, b0, d0, c0, hk⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : -1 * env "c" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  have hκ : ((env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "d" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "d" * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  obtain ⟨hβ, β0⟩ := complex_cube_root_two
  have hs : ComplexFunctions.sqrt (-1 * env "c") ^ 2 = -1 * env "c" := by rw [complex_sqrt_sq]
  have r0 := complex_sqrt_three_ne_zero
  have s0 : ComplexFunctions.sqrt (-1 * env "c") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, ⟨_, h2⟩, ⟨h', h3⟩, _, h4⟩ => ?_, ?_⟩
  · have w0 := h'.2.2
    simp only [cpow_two_thirds, pow_eq_zero_iff (two_ne_zero), hcs, c0, b0, hk, r0, s0, β0, OfNat.ofNat_ne_zero, w0, h.1, h1, h2, h3, h4, fd _ h2, fd _ h3, mul_eq_zero, not_false_eq_true, true_or,
      true_and, and_true, or_self]
  · obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, -, h4⟩ := hC.self_of_nhds
    have hu := hF.self_of_nhds
    have D := hasDerivAt_principal_cubic_square_root_four (ε := -1) (a := env "a") hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (by simpa using hasDerivAt_complex_arctan_one_add_one_mul_sq) (by norm_num) hβ
      complex_sqrt_three_sq hs hκ b0 c0 (by linear_combination ha) (hu.1.resolve_right fun h => hu.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [cpow_two_thirds]
    ring

end OSR.Rubi
