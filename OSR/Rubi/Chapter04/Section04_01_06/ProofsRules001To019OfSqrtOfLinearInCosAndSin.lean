module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.CosineSineSum
import OSR.Rubi.Chapter04.Section04_01_06.Lemmas.SamplePythagoreanTriple
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.conditions rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.body rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.result rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (e := 3 * 2⁻¹)
      (r := I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 * (a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H7 ⊢
  have hn1 : a ^ 2 - b ^ 2 - c ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : e * (a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2) * I.root (a + b * I.cos (d + e * x) + c * I.sin
      (d + e * x)) 2 ≠ 0 := by
    rw [show e * (a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2) * I.root (a + b * I.cos (d + e * x) + c * I.sin
        (d + e * x)) 2 = e * I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
        (a ^ 2 - b ^ 2 - c ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))) (hn1)
  refine ⟨hr1, ⟨⟨⟨hr1, hn2⟩, H1⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (((-1) * 2 * b ^ 2 - c ^ 2) / (I.root (a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x)) 2 * (a + b * I.cos (d + e * x) + c * I.sin
      (d + e * x)) * (a ^ 2 - b ^ 2 - c ^ 2))) (L.fn.cos_sq_eq (d + e * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((1) / (I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
      (a ^ 2 - b ^ 2 - c ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((b ^ 2) / (I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 *
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a ^ 2 - b ^ 2 - c ^ 2)))
      (L.fn.cos_sq_eq (d + e * x)) ?_
  have hx1 : I.root (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 ≠ 0 := (L.root_ne_zero hr1
      (L.pow.ne_zero _ _ H6))
  have hx2 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a ^ 2 - b ^ 2 - c ^ 2 = a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 by ring]
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize I.root (a + b * X1 + c * X2) 2 = X3 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_06Rule019OneOverThreeHalvesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: at a = 5, b = 3, c = 4, d = 0, e = 1, x = arccos(3/5) + π, the integrand is √0 = 0,
but the result divides by it. -/
theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined Section04_01_06.sampleWithPythagoreanTriple (Real.arccos (3 / 5) + Real.pi) ?_ (.of_forall fun v => ?_) ?_
  · norm_num [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]
  · have h : 0 ≤ 5 + 3 * Real.cos v + 4 * Real.sin v := by
      nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (4 * Real.cos v - 3 * Real.sin v)]
    simpa [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using h
  · norm_num [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Section04_01_06.sampleWithPythagoreanTriple, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real, Section04_01_06.real_cos_arccos_three_fifths, Section04_01_06.real_sin_arccos_three_fifths,
      Real.cos_add_pi, Real.sin_add_pi]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `a + b cos θ + c sin θ` is off the branch cut at `t`, and not `0`, where its root has a value near `t`. -/
theorem Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually {a b c d e t : ℂ} (hb : b ≠ 0) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ∈ Complex.slitPlane ∨
      a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) = 0) :
    a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ∈ Complex.slitPlane :=
  (hasNonzeroDerivativeNear_cosine_add_sine (E := HeadInterpretation.none) (b := a) (a := b) (c := c) (d := d) (.inl hb) he).mem_slitPlane_of_sqrt_defined
    (.of_forall fun v => by
      change DifferentiableAt ℂ (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) v
      fun_prop) h

/-- A root off the branch cut is not `0`. -/
theorem Section04_01_06.sqrt_ne_zero_of_mem_slitPlane {u : ℂ} (h : u ∈ Complex.slitPlane) : ComplexFunctions.sqrt u ≠ 0 := by
  have h1 := InterpretationLaws.complex.root_ne_zero (u := u) (by simpa [FieldInterpretation.complex, intValue?_two_complex] using Or.inl h)
    (Complex.slitPlane_ne_zero h)
  simpa [FieldInterpretation.complex] using h1

/-- Over ℂ the integrand has no value near a zero of `a + b cos θ + c sin θ`, so the result has one. -/
theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.Holds .complex := by
  intro env hc t hF
  simp [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, -eventually_and] at hc hF ⊢
  obtain ⟨h1, -, b0, e0, c0⟩ := hc
  have h2 := hF.eventually_nhds.mono fun v hv => Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hv
  refine ⟨h2.mono fun v hv => ⟨.inl hv, e0, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hv⟩, ?_⟩
  have h3 := h2.self_of_nhds
  have h4 := Section04_01_06.hasDerivAt_antiderivative_of_sqrt_cosine_sine (a := env "a") (b := env "b") (c := env "c") (d := env "d") (t := t)
    InterpretationLaws.complex InverseFunctionDerivativeLaws.complex e0 (by linear_combination h1)
    (by simpa [FieldInterpretation.complex, intValue?_two_complex] using Or.inl h3) (Complex.slitPlane_ne_zero h3)
  simp only [FieldInterpretation.complex] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

/-- Where `b² + c² = 0`, `T = b cos θ + c sin θ` is not `0`, and `b T'/(c e) = T`. -/
theorem Section04_01_06.hasDerivAt_isotropic_cosine_add_sine {b c d e t : ℂ} (h : b ^ 2 + c ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0) :
    b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 ∧
      HasDerivAt (fun v => b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v))
        ((b * (e⁻¹ * c⁻¹))⁻¹ * (b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))) t := by
  have h1 := Complex.sin_sq_add_cos_sq (d + e * t)
  refine ⟨fun h2 => pow_ne_zero 2 b0 ?_, ?_⟩
  · linear_combination (b * Complex.cos (d + e * t) - c * Complex.sin (d + e * t)) * h2 - b ^ 2 * h1 +
      Complex.sin (d + e * t) ^ 2 * h
  · have h3 := hasDerivAt_cosine_add_sine (a := 0) (b := b) (c := c) (d := d) (e := e) (t := t) TrigAndExpLaws.complex
    simp only [zero_add] at h3
    refine h3.congr_deriv ?_
    change e * (c * Complex.cos (d + e * t) + -1 * b * Complex.sin (d + e * t)) = _
    field_simp
    linear_combination -Complex.sin (d + e * t) * h

/-- The residual integrand of `rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution` and `rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution` has a value around `T(t)`. -/
theorem Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine {a b c d e t : ℂ} (h : b ^ 2 + c ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0)
    (hs : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ∈ Complex.slitPlane) :
    ∀ᶠ u in 𝓝 (b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t)), a + u ∈ Complex.slitPlane ∧ u ≠ 0 := by
  refine ((by fun_prop : ContinuousAt (fun u : ℂ => a + u) _).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds ?_)).and (eventually_ne_nhds (hasDerivAt_isotropic_cosine_add_sine h b0 c0 e0).1)
  simpa only [add_assoc] using hs

/-- Where the root has a value near `t`, `a + T(t)` is off the branch cut, so the residual integrand has a
value around `T(t)`. -/
theorem rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution_holds_complex_integer_exponents : rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.Holds .complex := by
  intro env hc t hF
  simp [rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAt, assignmentWithSubstitutedIntegralValues, List.lookup, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 (Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hF)).mono fun u hu => ⟨.inl hu.1, hu.2⟩,
    fun Φ hΦ => ⟨⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  rw [← add_assoc]
  field_simp

theorem rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution_holds_complex_integer_exponents : rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.Holds .complex := by
  intro env hc t hF
  simp [rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAt, assignmentWithSubstitutedIntegralValues, List.lookup, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  have hs := Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 (hF.mono fun v hv => hv.1)
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 hs).mono fun u hu => ⟨.inl hu.1, hu.2, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hu.1⟩,
    fun Φ hΦ => ⟨⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  have h3 := Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hs
  rw [← add_assoc]
  field_simp

def rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.heads : List HeadSemantics := []

/-- Instance: `a = b = e = 1`, `c = I`, `d = 0`, at `x = 0`.
The radicand is `2` and the linear trigonometric term is `1`. -/
theorem rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.heads rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  intro env hc t hF
  simp [rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, K.pow_neg_one, K.pow_two, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 (Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hF)).mono fun u hu => ⟨.inl hu.1, .inl hu.2⟩,
    fun Φ hΦ => ⟨.inl ⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  rw [← add_assoc]
  field_simp

def rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.heads : List HeadSemantics := []

/-- Instance: `a = b = e = 1`, `c = I`, `d = 0`, at `x = 0`.
The radicand is `2` and the linear trigonometric term is `1`. -/
theorem rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.heads rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  intro env hc t hF
  simp [rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, K.pow_neg_one, K.pow_two, -eventually_and] at hc hF ⊢
  obtain ⟨h, -, b0, e0, c0⟩ := hc
  have hs := Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 (hF.mono fun v hv => hv.1)
  refine ⟨(Section04_01_06.eventually_add_mem_slitPlane_near_isotropic_cosine_add_sine h b0 c0 e0 hs).mono fun u hu => ⟨.inl hu.1, .inl ⟨hu.2, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hu.1⟩⟩,
    fun Φ hΦ => ⟨.inl ⟨c0, e0⟩, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Section04_01_06.hasDerivAt_isotropic_cosine_add_sine (d := env "d") (t := t) h b0 c0 e0
  refine ((hΦ.comp t h2).const_mul _).congr_deriv ?_
  have h3 := Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hs
  rw [← add_assoc]
  field_simp

def rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.heads : List HeadSemantics := []

/-- Instance: `a = b = e = 1`, `c = I`, `d = 0`, at `x = 0`.
The radicand is `2` and the linear trigonometric term is `1`. -/
theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.heads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  intro env hc t hF
  simp [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, K.pow_two, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨h1, -, b0, e0, c0⟩ := hc
  have h2 := hF.eventually_nhds.mono fun v hv => Section04_01_06.cosine_add_sine_mem_slitPlane_of_eventually b0 e0 hv
  refine ⟨h2.mono fun v hv => ⟨.inl hv, .inl ⟨e0, Section04_01_06.sqrt_ne_zero_of_mem_slitPlane hv⟩⟩, ?_⟩
  have h3 := h2.self_of_nhds
  have h4 := Section04_01_06.hasDerivAt_antiderivative_of_sqrt_cosine_sine (a := env "a") (b := env "b") (c := env "c") (d := env "d") (t := t)
    InterpretationLaws.complex InverseFunctionDerivativeLaws.complex e0 (by linear_combination h1)
    (by simpa [FieldInterpretation.complex, intValue?_two_complex] using Or.inl h3) (Complex.slitPlane_ne_zero h3)
  simp only [FieldInterpretation.complex] at h4
  refine h4.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm` with a change: the zeros of a + b cos θ + c sin θ are left out (`excluded`). Without it: over
ℝ the integrand is 0 there, but the result divides by it. -/
def rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule := {rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm with
  id := rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
  excluded := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]}

/-- The heads `rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate` uses. -/
def rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads : List HeadSemantics := []

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.conditions rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.excluded := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  replace hc := L.allConditionsHold_of_conditions hc
  simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm] at hc
  read_rule at hc
  obtain ⟨ha, a0, -, e0, -⟩ := hc
  exact (Section04_01_06.cosine_add_sine_zeros_isolated (b := env "b") (c := env "c") (d := env "d") L.fn e0 (by linear_combination ha) a0).mono fun v hv =>
    ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; simpa [exprValue] using hv⟩

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) : AntiderivativeHoldsForAllExponents I P "x" rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.conditions
    (undefinedAtZerosOf rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.excluded) rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hc t hF => ?_
  replace hc := L.allConditionsHold_of_conditions hc
  have hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.body ∧
      ∀ e ∈ rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.excluded, exprValue I P (Function.update env "x" v) e ≠ 0 :=
    hF.mono fun v hv => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hv.2 e he).2⟩
  simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm, List.mem_singleton, forall_eq] at hc hF
  read_rule at hc hF
  obtain ⟨ha, a0, b0, e0, c0⟩ := hc
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section04_01_06.hasDerivAt_antiderivative_of_sqrt_cosine_sine (a := env "a") (d := env "d") L ic e0 (by linear_combination ha) hF.self_of_nhds.1 hF.self_of_nhds.2)
    ?_ (hF.mono fun v hv => ⟨?_, ?_⟩)
  · simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm]; read_rule
  · simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm]; read_rule; exact ⟨hv.1, mul_ne_zero e0 (L.root_ne_zero hv.1 hv.2)⟩
  · simp only [rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedForm]; read_rule

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩⟩

theorem rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate.heads], fun E _ =>
    ⟨rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule001SqrtOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)⟩⟩

end

end OSR.Rubi
