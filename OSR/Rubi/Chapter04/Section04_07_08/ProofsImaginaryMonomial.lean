module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedImaginaryMonomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ImaginaryLogarithmFactor
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.7.8: a sine or cosine of `a + b ln(c x^n)` as two powers of `x` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      env "c" * (PowerExtension.complexWithHeads E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
    simp [rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv.1,
    HasNonzeroDerivativeNear.congr (f := fun v => env "c" * (PowerExtension.complexWithHeads E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_pow_div hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalWithPowers]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.result rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := hasDerivAt_const t (1 : ℂ)
  have k1 := hasDerivAt_monomial_quotient_zero E (R := fun _ => (1 : ℂ)) (k := -(Complex.I * b * d)) (r := 0)
    (s := -(Complex.I * b * d * n)) hR (by simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient_zero E (R := fun _ => (1 : ℂ)) (k := Complex.I * b * d) (r := 0)
    (s := Complex.I * b * d * n) hR (by simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (Complex.I * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (-Complex.I * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (-(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (Complex.I * b * d * n)).self_of_nhds
  linear_combination (Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (-Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (-Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2 -
    1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * Complex.sin (d * (a + b * Complex.log (c * t ^ n))) * Complex.I_sq

theorem rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      env "c" * (PowerExtension.complexWithHeads E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
    simp [rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv.1,
    HasNonzeroDerivativeNear.congr (f := fun v => env "c" * (PowerExtension.complexWithHeads E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_pow_div hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalWithPowers]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.result rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := hasDerivAt_const t (1 : ℂ)
  have k1 := hasDerivAt_monomial_quotient_zero E (R := fun _ => (1 : ℂ)) (k := -(Complex.I * b * d)) (r := 0)
    (s := -(Complex.I * b * d * n)) hR (by simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient_zero E (R := fun _ => (1 : ℂ)) (k := Complex.I * b * d) (r := 0)
    (s := Complex.I * b * d * n) hR (by simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (1 * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (1 * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (-(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (Complex.I * b * d * n)).self_of_nhds
  linear_combination (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2

theorem rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      env "c" * (PowerExtension.complexWithHeads E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
    simp [rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv.1,
    HasNonzeroDerivativeNear.congr (f := fun v => env "c" * (PowerExtension.complexWithHeads E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_pow_div hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalWithPowers]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.result rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q, env "i" = i, env "r" = r at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨hr, ⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := K.hasDerivAt_const_mul_pow_div hr.self_of_nhds
  have k1 := hasDerivAt_monomial_quotient_zero E (R := fun v => (i * v) ^ r) (k := -(Complex.I * b * d)) (r := r)
    (s := r + -(Complex.I * b * d * n)) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient_zero E (R := fun v => (i * v) ^ r) (k := Complex.I * b * d) (r := r)
    (s := r + Complex.I * b * d * n) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (Complex.I * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (-Complex.I * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (r + -(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (r + Complex.I * b * d * n)).self_of_nhds
  linear_combination (Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (-Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (-Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2 -
    ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * Complex.sin (d * (a + b * Complex.log (c * t ^ n))) * Complex.I_sq

theorem rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      env "c" * (PowerExtension.complexWithHeads E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
    simp [rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv.1,
    HasNonzeroDerivativeNear.congr (f := fun v => env "c" * (PowerExtension.complexWithHeads E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_pow_div hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalWithPowers]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.body rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.result rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q, env "i" = i, env "r" = r at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨hr, ⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := K.hasDerivAt_const_mul_pow_div hr.self_of_nhds
  have k1 := hasDerivAt_monomial_quotient_zero E (R := fun v => (i * v) ^ r) (k := -(Complex.I * b * d)) (r := r)
    (s := r + -(Complex.I * b * d * n)) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient_zero E (R := fun v => (i * v) ^ r) (k := Complex.I * b * d) (r := r)
    (s := r + Complex.I * b * d * n) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (1 * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (1 * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (r + -(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (r + Complex.I * b * d * n)).self_of_nhds
  linear_combination (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2

end OSR.Rubi
