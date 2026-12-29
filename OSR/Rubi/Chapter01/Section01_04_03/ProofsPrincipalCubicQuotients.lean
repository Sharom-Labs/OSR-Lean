module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicBinomialLinearFractionsOverC
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To031WithSqrtOfSumWithSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules054To063OfSumOfXPowerAndSqrtBinomial -- shake: keep (proof discovery)
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialLinearFractions
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PrincipalListedCuts
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# Linear fractions with the principal constant cube root

The constant cube root of `b` need not avoid the negative real axis.
The derivative and variation arguments use its cube and nonvanishing;
all varying roots and inverse functions retain their written cuts.
-/


@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

local notation "J" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" E => PowerExtension.complexWithHeads E

/-- Keep the printed cubic fraction and its varying cuts, with the principal cube root of `b`. -/
def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot : CalculusRule :=
  { rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate with
    id := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.id ++ "WithPrincipalCubeRoot"
    legacyId := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.legacyId
    description := "The written cubic fraction with the principal constant cube root and the original varying cuts"
    conditions := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm.conditions }

def rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.heads : List HeadSemantics := []

private theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_thin (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ∀ c ∈ rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues (J E) (Q E) .complex env c) :
    ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.body) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v)
        (undefinedOnBranchCutsOf rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.body rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.offCutComplex) := by
  intro t ht
  refine (principal_cuts_of_varying env (es := rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.offCutComplex) ?_ t ht).mono fun _ h =>
    h.mono fun _ hv => hasValueOffCuts_undefinedOnBranchCutsOf hv.1 hv.2
  intro t hF e he'
  simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he'
  simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨he, hc, e0, f0, c0, d0, a0, b0⟩ := hc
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
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]); norm_num
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self])

/-- The derivative only depends on the cube of the stationary root. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_holds_complex :
    rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.HoldsForAllExponentsWithHeads rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.heads], fun E _ => ⟨?_, ?_, ?_⟩⟩
  · intro _ env hc t hF
    exact rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_thin E env hc t hF
  · intro env hc t hF e he
    cases he
  · simp only [CalculusRule.HoldsOnDomain, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, undefinedAtZerosOf]
    intro env hc t ht
    have hv : ∀ e ∈ rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.offCutComplex, e.variesWith ["x"] = true := by decide +revert
    have hh := ht.mono fun _ h => hasValueOffCuts_listed hv h
    have hF := hh.mono fun _ h => h.1
    have hC := hh.mono fun _ h => h.2
    clear ht hh
    simp only [rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons,
      List.any_nil, List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, String.reduceBEq,
      Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF hC ⊢
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    read_rule at hc hF hC ⊢
    obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
    have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
    have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
    obtain ⟨he, hc, e0, f0, c0, d0, a0, b0⟩ := hc
    have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
    have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
    have r0 := complex_sqrt_three_ne_zero
    have h : 2 * env "b" * env "c" ^ 3 = env "a" * env "d" ^ 3 := by linear_combination hc
    refine ⟨hC.mono fun v h' => ?_, ?_⟩
    · have hu := h'.2.2.1.2
      have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
      simp only [h'.1.2, Complex.slitPlane_ne_zero h'.2.1, Complex.slitPlane_ne_zero h'.2.2.2,
        b0, q0, r0, d0, c0, w0, hu, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq, not_false_eq_true, or_true, true_or, true_and, and_true, or_self, and_self]; norm_num
    · have h' := hC.self_of_nhds
      exact hasDerivAt_complex_linear_quotient_cubic_root h'.2.2.1.2 complex_sqrt_three_sq hq h (by linear_combination he) q0 c0 d0 h'.1.2 h'.2.1 h'.2.2.2

/-- Negative `b` is admitted; at `x = i/2` the varying cubic avoids the cut. -/
theorem rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then (-2) else if k = "b" ∨ k = "e" then -1 else 1
    (∀ c ∈ rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
        (Function.update env "x" (Complex.I / 2)) rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot.body := by
  have hQ : ((-2 : ℂ) + -(Complex.I / 2 * (Complex.I / 2) * (Complex.I / 2))) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hN := Complex.slitPlane_ne_zero hQ
  norm_num [hQ, hN, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_natCast, intValue_complex_neg_one, intValue_complex_three,
    complexWithHeads_powDefined_third_iff, complexWithHeads_powDefined_two_thirds_iff,
    pow_succ]
  exact Or.inr (Or.inr ⟨by
    intro h
    have h' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.div_ofNat_re] at h', -1, by norm_num⟩)

/-- Keep the printed cubic fraction and its varying cuts, with the principal cube root of `b`. -/
def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot : CalculusRule :=
  { rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate with
    id := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.id ++ "WithPrincipalCubeRoot"
    legacyId := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate.legacyId
    description := "The written cubic fraction with the principal constant cube root and the original varying cuts"
    conditions := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm.conditions }

def rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.heads : List HeadSemantics := []

private theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot_thin (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ∀ c ∈ rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues (J E) (Q E) .complex env c) :
    ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.body) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v)
        (undefinedOnBranchCutsOf rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.body rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.offCutComplex) := by
  intro t ht
  refine (principal_cuts_of_varying env (es := rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.offCutComplex) ?_ t ht).mono fun _ h =>
    h.mono fun _ hv => hasValueOffCuts_undefinedOnBranchCutsOf hv.1 hv.2
  intro t hF e he
  simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨hc, c0, d0, a0, b0⟩ := hc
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
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]); norm_num
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self]); norm_num
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]
  · refine ⟨?_, V5.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self])
  · refine ⟨?_, V3.congr fun v => by simp [evalWithPowers, pr, sq, cpow_two_thirds, Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons, List.any_nil, List.contains_cons, List.contains_nil, beq_self_eq_true, String.reduceBEq, Bool.or_false, Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and]; read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
    two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self]; (simp only [q0, r0, d0, w0, hu, b0, Complex.slitPlane_ne_zero hu, ne_eq, true_and, eq_self, mul_eq_zero, not_false_eq_true, true_and, and_true, or_self])

/-- The derivative only depends on the cube of the stationary root. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot_holds_complex :
    rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.HoldsForAllExponentsWithHeads rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.heads], fun E _ => ⟨?_, ?_, ?_⟩⟩
  · intro _ env hc t hF
    exact rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot_thin E env hc t hF
  · intro env hc t hF e he
    cases he
  · simp only [CalculusRule.HoldsOnDomain, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, undefinedAtZerosOf]
    intro env hc t ht
    have hv : ∀ e ∈ rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.offCutComplex, e.variesWith ["x"] = true := by decide +revert
    have hh := ht.mono fun _ h => hasValueOffCuts_listed hv h
    have hF := hh.mono fun _ h => h.1
    have hC := hh.mono fun _ h => h.2
    clear ht hh
    simp only [rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, List.cons_append, List.nil_append, List.map_nil, List.any_cons,
      List.any_nil, List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, String.reduceBEq,
      Bool.true_or, Bool.false_or, PrincipalDomain.complex, true_and] at hc hF hC ⊢
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    read_rule at hc hF hC ⊢
    obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
    have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
    have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, complexWithHeads_powDefined_third_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, cpow_two_thirds,
      two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, ln, ld, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
    obtain ⟨hc, c0, d0, a0, b0⟩ := hc
    have hq : (env "b" ^ (3⁻¹ : ℂ)) ^ 3 = env "b" := Complex.cpow_ofNat_inv_pow _ 3
    have q0 : env "b" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
    have r0 := complex_sqrt_three_ne_zero
    have h : 2 * env "b" * env "c" ^ 3 = env "a" * env "d" ^ 3 := by linear_combination hc
    refine ⟨hC.mono fun v h' => ?_, ?_⟩
    · have hu := h'.2.2.2.1.1.2
      have w0 : (env "a" + env "b" * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
      simp only [h'.1.2, h'.2.1.2, Complex.slitPlane_ne_zero h'.2.2.1, Complex.slitPlane_ne_zero h'.2.2.2.1.2, Complex.slitPlane_ne_zero h'.2.2.2.2.2,
        b0, q0, r0, d0, c0, w0, hu, OfNat.ofNat_ne_zero, pow_eq_zero_iff, mul_eq_zero, ne_eq, not_false_eq_true, or_true, true_or, true_and, and_true, or_self, and_self]; norm_num
    · have h' := hC.self_of_nhds
      exact hasDerivAt_complex_linear_reciprocal_cubic_two_thirds h'.2.2.2.1.1.2 complex_sqrt_three_sq hq h q0 c0 d0 h'.1.2 h'.2.1.2 h'.2.2.1 h'.2.2.2.1.2 h'.2.2.2.2.2

/-- Negative `b` is admitted; at `x = i/2` the varying cubic avoids the cut. -/
theorem rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "a" then (-2) else if k = "b" ∨ k = "e" then -1 else 1
    (∀ c ∈ rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
        (Function.update env "x" (Complex.I / 2)) rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot.body := by
  have hQ : ((-2 : ℂ) + -(Complex.I / 2 * (Complex.I / 2) * (Complex.I / 2))) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hN := Complex.slitPlane_ne_zero hQ
  norm_num [hQ, hN, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormWithPrincipalCubeRoot, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedFormAwayFromBranchCutsNondegenerate, rubi01_04_03Rule055OneOverProductOfLinearAndCubicBinomialToTwoThirdsClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_natCast, intValue_complex_neg_one, intValue_complex_three,
    complexWithHeads_powDefined_third_iff, complexWithHeads_powDefined_two_thirds_iff,
    pow_succ]
  exact Or.inr (Or.inr ⟨by
    intro h
    have h' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.div_ofNat_re] at h', -1, by norm_num⟩)

end OSR.Rubi
