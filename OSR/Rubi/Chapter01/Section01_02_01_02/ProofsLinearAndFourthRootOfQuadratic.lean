module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.LinearFourthRootLogarithm
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-!
# The reciprocal of a linear binomial and the fourth root of a quadratic one over ℝ and ℂ

The closed form of `1/((d + e x) (a + c x²)^(1/4))` for `c d² + 2 a e² = 0` holds over ℂ off the cuts of its inverse tangent and logarithm. Over ℝ it
holds with the reciprocal argument of the inverse tangent. The printed rule leaves out points where the printed argument has a pole.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression and leave out the cuts of the inverse tangent and the logarithm and the poles of their arguments. -/
def rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm with
  id := rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)))) (.int (-1)))) (.int 2)),
    (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1))))]
  description := "Fourth-root antiderivative with c d^2 + 2 a e^2 = 0, off the cuts of its inverse tangent and logarithm" }

def rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, complex_sqrt_eq_fourth_root_sq (_ + _), sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and,
    and_true, or_self] at hc hF
  obtain ⟨hc, ⟨hi, -, hr⟩, d0, e0, c0⟩ := hc
  simp only [Complex.zero_re] at hr
  have a0 : env "a" ≠ 0 := fun h => by simp [h] at hr
  have hm : -1 * env "a" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  have q0 : (-1 * env "a") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have h : env "c" * env "d" ^ 2 + 2 * env "a" * env "e" ^ 2 = 0 := by linear_combination hc
  replace hF : ∀ᶠ v in 𝓝 t, -1 + -1 * env "c" * v ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := hF.mono fun v hv => (quadratic_binomial_mem_slitPlane_iff hi hr).1 hv.1
  obtain ⟨N, V1, V2⟩ := linear_fourth_root_logarithm_varies h a0 c0 d0 e0 hF
  rcases he with rfl | rfl
  · refine ⟨?_, V1.congr fun v => by simp [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF, N] with v hu ⟨n1, n2⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, complex_sqrt_eq_fourth_root_sq (_ + _), sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and,
    and_true, or_self]
    simp only [hu, n1, n2, a0, e0, OfNat.ofNat_ne_zero, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_self]
  · refine ⟨?_, V2.congr fun v => by simp [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, mul_assoc]⟩
    filter_upwards [nhdsWithin_le_nhds hF, N] with v hu ⟨n1, n2⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, complex_sqrt_eq_fourth_root_sq (_ + _), sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and,
    and_true, or_self]
    simp only [hu, n1, n2, a0, e0, OfNat.ofNat_ne_zero, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_self]

theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, complex_sqrt_eq_fourth_root_sq (_ + _), sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and,
    and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨hi, -, hr⟩, d0, e0, c0⟩ := hc
  simp only [Complex.zero_re] at hr
  have a0 : env "a" ≠ 0 := fun h => by simp [h] at hr
  have hm : -1 * env "a" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  have q0 : (-1 * env "a") ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have h : env "c" * env "d" ^ 2 + 2 * env "a" * env "e" ^ 2 = 0 := by linear_combination hc
  have hh := hF.self_of_nhds
  have hu := (quadratic_binomial_mem_slitPlane_iff hi hr).1 hh.1
  have L0 : env "d" + env "e" * t ≠ 0 := left_ne_zero_of_mul hh.2
  have ew := fourth_root_quadratic_binomial_eq_mul hi hr (Complex.slitPlane_ne_zero hu)
  refine ⟨hC.mono fun v h' => ?_, ?_⟩
  · simp only [h'.1.1, h'.1.2, h'.2.1, h'.2.2, Complex.slitPlane_ne_zero h'.2.2, hm, q0, a0, e0, OfNat.ofNat_ne_zero, mul_eq_zero, ne_eq, not_false_eq_true, true_or, true_and, and_true, or_self, and_self]
  · have h' := hC.self_of_nhds
    rw [ew]
    exact hasDerivAt_complex_linear_fourth_root_logarithm h a0 d0 e0 q0 hu L0 h'.1.1.2.2 h'.1.2 h'.2.2

/-- At `a = -1`, `c = 2`, `d = e = 1` the conditions hold, and the integrand is defined near `x = 1 + √3`. -/
theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex (E : HeadInterpretation ℂ) :
    (∀ c ∈ rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (fun s => if s = "a" then -1 else if s = "c" then 2 else 1) c) ∧
      ∀ᶠ v in 𝓝 (1 + ((√3 : ℝ) : ℂ)), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update (fun s => if s = "a" then -1 else if s = "c" then 2 else 1) "x" v) rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.body := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have p3 : 0 < √3 := by positivity
  constructor
  · norm_num [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, complex_sqrt_eq_fourth_root_sq (_ + _), sq, sr, ac, ad, ln, ld, lt, one_mul, true_or, true_and,
    and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + 2 * v ^ 2) (1 + ((√3 : ℝ) : ℂ)) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v) (1 + ((√3 : ℝ) : ℂ)) := by fun_prop
    have e1 : -1 + 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 = ((7 + 4 * √3 : ℝ) : ℂ) := by push_cast; linear_combination 2 * h3
    have e2 : 1 + (1 + ((√3 : ℝ) : ℂ)) = ((2 + √3 : ℝ) : ℂ) := by push_cast; ring
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by change _ + _ ∈ _; rw [e1, Complex.ofReal_mem_slitPlane]; positivity)),
      c2.eventually_ne (by change _ + _ ≠ _; rw [e2]; exact Complex.ofReal_ne_zero.2 (by positivity))] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1)))⟩

/-- The variant leaves something: with `a = -1`, `c = 2`, `d = e = 1`, its conditions hold, and near some point the integrand and the listed expressions are off the cuts. -/
theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_applies_complex (E : HeadInterpretation ℂ) :
    ∃ (env : String → ℂ) (s : ℂ), (∀ c ∈ rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex) := by
  obtain ⟨hc, hF⟩ := rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex E
  obtain ⟨s, hs⟩ := (rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin E _ hc _ hF).exists
  exact ⟨_, s, hc, hs⟩

/-- The printed rule fails over ℂ at `a = -1`, `c = 2`, `d = e = 1` and `x = 1 + √3`: the integrand is defined there, and the
argument of the printed `arctan` divides by `1 + x - √(2 x² - 1) = 0`. -/
theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : 0 < √3 := by positivity
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then -1 else if s = "c" then 2 else 1) (1 + ((√3 : ℝ) : ℂ)) (rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).1 (rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm] at h
  read_rule at h
  simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, sq, sr, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
    exists_int_eq_two_iff, inv_four_int_or_iff, Complex.cpow_neg_one, Complex.cpow_two, one_mul, or_self, true_and, true_or] at h
  refine h.1.2.1.2.2 ?_
  have e : ComplexFunctions.sqrt (-1 + -1 * 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 * (-1)⁻¹) = ((2 + √3 : ℝ) : ℂ) := by
    rw [show (-1 : ℂ) + -1 * 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 * (-1)⁻¹ = (((2 + √3) ^ 2 : ℝ) : ℂ) by
      rw [show (2 + √3) ^ 2 = -1 + 2 * (1 + √3) ^ 2 by linear_combination -h3]; push_cast; norm_num,
      complex_sqrt_ofReal (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  push_cast
  norm_num
  ring

theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation .none).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : 0 < √3 := by positivity
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "a" then -1 else if s = "c" then 2 else 1) (by constants_off_cuts [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm]) (1 + ((√3 : ℝ) : ℂ)) (rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).1 (rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_instance_complex .none).2 fun h => ?_
  dsimp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm] at h
  read_rule at h
  simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, sq, sr, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
    exists_int_eq_two_iff, inv_four_int_or_iff, Complex.cpow_neg_one, Complex.cpow_two, one_mul, or_self, true_and, true_or] at h
  refine h.1.2.1.2.2 ?_
  have e : ComplexFunctions.sqrt (-1 + -1 * 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 * (-1)⁻¹) = ((2 + √3 : ℝ) : ℂ) := by
    rw [show (-1 : ℂ) + -1 * 2 * (1 + ((√3 : ℝ) : ℂ)) ^ 2 * (-1)⁻¹ = (((2 + √3) ^ 2 : ℝ) : ℂ) by
      rw [show (2 + √3) ^ 2 = -1 + 2 * (1 + √3) ^ 2 by linear_combination -h3]; push_cast; norm_num,
      complex_sqrt_ofReal (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  push_cast
  norm_num
  ring

/-- The printed rule fails over ℝ at the same point as over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  have sr (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : 0 < √3 := by positivity
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then -1 else if s = "c" then 2 else 1) (1 + √3) ?_ ?_ fun h => ?_
  · norm_num [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr]
  · dsimp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + 2 * v ^ 2) (1 + √3) := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => 1 + v) (1 + √3) := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by nlinarith)), c2.eventually_ne (show 1 + (1 + √3) ≠ 0 by positivity)] with v h1 h2
    exact ⟨h1, mul_ne_zero h2 (Real.rpow_pos_of_pos h1 _).ne'⟩
  · dsimp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, toInt, p4, sr, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff,
      Real.rpow_neg_one, Real.rpow_two, one_mul, or_self, true_and, true_or] at h
    refine h.1.2.1.2.2 ?_
    change _ + _ * √_ = 0
    rw [show (-1 : ℝ) + -1 * 2 * (1 + √3) ^ 2 * (-1)⁻¹ = (2 + √3) ^ 2 by norm_num; linear_combination h3, Real.sqrt_sq (by positivity)]
    norm_num
    ring

/-- Take the reciprocal of the argument of the inverse tangent, which has no poles, and change the sign. -/
def rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected : CalculusRule := { rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm with
  id := rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm.id ++ "ReciprocalArctangentCorrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.var "e")) (.int (-1))))) (.app1 .arctan (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)))) (.pow (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.var "e")) (.int (-1)))) (.app1 .ln (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.int (-1))))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))))
  description := "Fourth-root antiderivative with c d^2 + 2 a e^2 = 0, with an argument of the inverse tangent that has no poles" }

def rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected_holds_real : rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  dsimp only [rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedFormReciprocalArctangentCorrected, rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have pn : ∀ u, (PowerExtension.realWithHeads E).powDefined u (-1) ↔ ¬u = 0 := fun u => (root_quadratic_readings_real).2.1 u
  have p4 : ∀ u, (PowerExtension.realWithHeads E).powDefined u 4⁻¹ ↔ 0 < u := fun u => (root_quadratic_readings_real).2.2.2.2.2 u
  have toInt : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).toInt? u = intValue? u := fun _ => rfl
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have ln : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => .rfl
  have sq (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have sr (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, pr, pn, p4, toInt, ar, ad, ln, ld, sq, sr, realWithHeads_lt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
    exists_int_eq_two_iff, exists_int_eq_neg_one_and_true_iff, inv_four_int_or_iff, Real.rpow_neg_one, Real.rpow_two, Real.rpow_ofNat, one_mul, true_or, true_and, and_true, or_self] at hc hF ⊢
  obtain ⟨hc, a1, d0, e0, c0⟩ := hc
  have a0 := a1.ne
  have q1 : 0 < -1 * env "a" := by linarith
  have q0 := (Real.rpow_pos_of_pos q1 (4⁻¹ : ℝ)).ne'
  have eu (v : ℝ) : env "a" + env "c" * v ^ 2 = -1 * env "a" * (-1 + -1 * env "c" * v ^ 2 * (env "a")⁻¹) := by field_simp; ring
  have near := hF.mono fun v ⟨h1, h2⟩ => (⟨pos_of_mul_pos_right (by rwa [eu] at h1) q1.le, left_ne_zero_of_mul h2⟩ :
    0 < -1 + -1 * env "c" * v ^ 2 * (env "a")⁻¹ ∧ env "d" + env "e" * v ≠ 0)
  have key := fun v (hv : 0 < -1 + -1 * env "c" * v ^ 2 * (env "a")⁻¹ ∧ env "d" + env "e" * v ≠ 0) =>
    hasDerivAt_real_linear_fourth_root_logarithm (by linear_combination hc) a0 d0 e0 q0 hv.1 hv.2
  rw [eu, Real.mul_rpow q1.le near.self_of_nhds.1.le]
  generalize (-1 * env "a") ^ (4⁻¹ : ℝ) = q at *
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  refine ⟨_, _, (key t near.self_of_nhds).2.2, rfl, near.mono fun v hv => ?_⟩
  obtain ⟨w0, l0, -⟩ := key v hv
  rw [← (fourth_root_square_cube hv.1).1]
  refine ⟨?_, rfl⟩
  have w1 := w0.ne'
  have u0 := hv.1.le
  have l1 := (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero w1)).2 l0
  have n2 := right_ne_zero_of_mul l0.ne'
  rw [ne_eq, inv_eq_zero] at n2
  simp only [q1, hv.1, u0, l0, n2, a0, e0, q0, w1, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self]

end OSR.Rubi
