module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.QuadraticRootQuotient
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.6 #33: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.body rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.result
      rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #34: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.body rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.result
      rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the radical formula wherever its discriminant roots and the new affine square roots exist. -/
def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting with
  id := "integration.rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)), .defined (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))),
    (.app2 .add (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x")))]
  description := "Quadratic square-root factors away from their branch cuts" }

def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = d = e = g = h = 1`, `c = f = -1`, near `x = 1/4`. -/
theorem rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, rootD] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (rootD _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have ha : a ≠ 0 := by assumption
  have bq : b + q ≠ 0 := (quartic_unit_factors ha hc0 hq).2.1
  have hf0 : f ≠ 0 := by assumption
  have hd0 : d ≠ 0 := by assumption
  have hD2 : I.rootDefined (e ^ 2 + -1 * 4 * d * f) 2 := (rootD _).2 (by assumption)
  have hs := L.root_sq _ hD2
  generalize I.root (e ^ 2 + -1 * 4 * d * f) 2 = s at *
  have es : e + s ≠ 0 := (quartic_unit_factors hd0 hf0 hs).2.1
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero bq⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hf0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero es⟩⟩, fun ⟨cut1, cut2, cut3, cut4⟩ => ?_⟩
  have w1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r1 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero bq) (quadratic_same_discriminant_factor hq) cut1 cut2 w1
  have w2 : I.rootDefined (d + e * t + f * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r2 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero es) (quadratic_same_discriminant_factor hs) cut3 cut4 w2
  have dr := r1.fun_mul r2
  simp only [zero_mul, mul_zero, add_zero] at dr
  refine ⟨?_, ?_, dr.congr_of_eventuallyEq (.of_forall fun x => ?_), ?_⟩
  rotate_left 2
  · simp only [mul_inv]; ring
  rotate_right 1
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals casesm* _ ∧ _
  all_goals have nz1 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut1), Complex.slitPlane_ne_zero cut1⟩).2.2.2
  all_goals have nz2 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut2), Complex.slitPlane_ne_zero cut2⟩).2.2.2
  all_goals have nz3 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut3), Complex.slitPlane_ne_zero cut3⟩).2.2.2
  all_goals have nz4 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut4), Complex.slitPlane_ne_zero cut4⟩).2.2.2
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)
  · simp only [mul_inv, one_mul]
    generalize I.root (b + q + 2 * c * t) 2 = R1 at nz1 ⊢
    generalize I.root (2 * a + (b + q) * t) 2 = R2 at nz2 ⊢
    generalize I.root (a + b * t + c * t ^ 2) 2 = W1 at *
    generalize I.root (e + s + 2 * f * t) 2 = R3 at nz3 ⊢
    generalize I.root (2 * d + (e + s) * t) 2 = R4 at nz4 ⊢
    generalize I.root (d + e * t + f * t ^ 2) 2 = W2 at *
    field_simp <;> ring
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)

/-- Keep the radical formula wherever its discriminant roots and the new affine square roots exist. -/
def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)), .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))),
    (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.var "x")))]
  description := "Quadratic square-root factors away from their branch cuts" }

def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = d = g = h = 1`, `c = f = -1`, near `x = 1/4`. -/
theorem rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, rootD] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (rootD _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have ha : a ≠ 0 := by assumption
  have bq : b + q ≠ 0 := (quartic_unit_factors ha hc0 hq).2.1
  have hf0 : f ≠ 0 := by assumption
  have hd0 : d ≠ 0 := by assumption
  have hD2 : I.rootDefined (-4 * d * f) 2 := (rootD _).2 (by assumption)
  have hs := L.root_sq _ hD2
  generalize I.root (-4 * d * f) 2 = s at *
  have hs0 : s ^ 2 = (0 : ℂ) ^ 2 + -1 * 4 * d * f := by linear_combination hs
  have es : s ≠ 0 := by simpa using (quartic_unit_factors hd0 hf0 hs0).2.1
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero bq⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hf0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero es⟩⟩, fun ⟨cut1, cut2, cut3, cut4⟩ => ?_⟩
  have w1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r1 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero bq) (quadratic_same_discriminant_factor hq) cut1 cut2 w1
  have w2 : I.rootDefined (d + f * t ^ 2) 2 := (rootD _).2 (by assumption)
  have w2' : I.rootDefined (d + 0 * t + f * t ^ 2) 2 := by simpa only [zero_mul, add_zero] using w2
  have r2 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (a := d) (b := 0) (c := f)
    (A := s) (B := 2 * f) (C := 2 * d) (D := s) (mul_ne_zero two_ne_zero es)
    (fun x => by simpa only [zero_add] using quadratic_same_discriminant_factor hs0 x) cut3 cut4 w2'
  simp only [zero_mul, add_zero] at r2
  have dr := r1.fun_mul r2
  simp only [zero_mul, mul_zero, add_zero] at dr
  refine ⟨?_, ?_, dr.congr_of_eventuallyEq (.of_forall fun x => ?_), ?_⟩
  rotate_left 2
  · simp only [mul_inv]; ring
  rotate_right 1
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals casesm* _ ∧ _
  all_goals have nz1 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut1), Complex.slitPlane_ne_zero cut1⟩).2.2.2
  all_goals have nz2 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut2), Complex.slitPlane_ne_zero cut2⟩).2.2.2
  all_goals have nz3 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut3), Complex.slitPlane_ne_zero cut3⟩).2.2.2
  all_goals have nz4 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut4), Complex.slitPlane_ne_zero cut4⟩).2.2.2
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)
  · simp only [mul_inv, one_mul]
    generalize I.root (b + q + 2 * c * t) 2 = R1 at nz1 ⊢
    generalize I.root (2 * a + (b + q) * t) 2 = R2 at nz2 ⊢
    generalize I.root (a + b * t + c * t ^ 2) 2 = W1 at *
    generalize I.root (s + 2 * f * t) 2 = R3 at nz3 ⊢
    generalize I.root (2 * d + (s) * t) 2 = R4 at nz4 ⊢
    generalize I.root (d + f * t ^ 2) 2 = W2 at *
    field_simp <;> ring
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed cube-root ratio where its new bases are off the cut. -/
def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting with
  id := "integration.rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting.conditions ++ [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  description := "Quadratic cube-root rewriting away from the new cuts" }

def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = f = h = 1`, `d = 1/3`, `g = 0`, near `x = I`. -/
theorem rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, complex_root_two_defined_iff E, one_mul, inv_three_int_or_iff] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : b ^ 2 + -1 * 4 * a * c ≠ 0 := by assumption
  generalize hk : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = k at *
  have hk0 : k ≠ 0 := hk ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hc0) (inv_ne_zero hD)
  have fa (v : ℂ) : k * a + b * k * v + c * k * v ^ 2 = k * (a + b * v + c * v ^ 2) := by ring
  simp only [fa]
  refine ⟨⟨.of_forall (fun _ => by tauto),
    (hasNonzeroDerivativeNear_of_quadratic (t := t) (a := a) (b := b) hc0 (fun _ => rfl)).const_mul hk0⟩, fun cut => ?_⟩
  have pw : P.powDefined (a + b * t + c * t ^ 2) 3⁻¹ := by assumption
  have pk : P.powDefined (k * (a + b * t + c * t ^ 2)) 3⁻¹ := .inl cut
  refine ⟨?_, ?_, L.hasDerivAt_scaled_power_div_power_eq_zero hk0 (hasDerivAt_quadratic_polynomial a b c t) pw pk, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nk := L.alg.ne_zero _ _ pk
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · simp only [mul_inv]
    generalize P.pow (k * (a + b * t + c * t ^ 2)) 3⁻¹ = V at nk ⊢
    generalize P.pow (a + b * t + c * t ^ 2) 3⁻¹ = W at *
    generalize d + e * t + f * t ^ 2 = J at *
    field_simp <;> ring

end

end OSR.Rubi
