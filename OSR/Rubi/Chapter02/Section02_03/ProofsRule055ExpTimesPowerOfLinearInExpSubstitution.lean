module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRule055
public import OSR.Toolkit.ExponentialRules
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules022To056OfPowerOfLinearInExpAndExpBySubstitution
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3 #95, with a locally constant factor, over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `y ^ p` for `y = e ^ L` moves with `L`, off the cut of the power. -/
theorem Section02_03.hasDerivAt_exponential_cpow (E : HeadInterpretation ℂ) {F q' t p : ℂ} {q : ℂ → ℂ}
    (hX : IsExponentialBase (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) F) (hq : HasDerivAt q q' t)
    (h : F ^ q t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => (F ^ q v) ^ p) ((F ^ q t) ^ p * (p * (Complex.log F * q'))) t := by
  have h0 := Complex.slitPlane_ne_zero h
  have h1 : HasDerivAt (fun v => F ^ q v) (F ^ q t * (Complex.log F * q')) t :=
    hX.hasDerivAt_pow (TrigAndExpLaws.complexWithHeads E) hq
  refine (h1.cpow_const h).congr_deriv ?_
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  field_simp

theorem Section02_03.hasDerivAt_affine_complex (c d v : ℂ) : HasDerivAt (fun v => c + d * v) d v :=
  (hasStrictDerivAt_affine c d v).hasDerivAt

/-- RUBI 2.3 #95 with a locally constant factor, off the cut of the power. -/
theorem rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected_holds_complex_with_heads_aux (E : HeadInterpretation ℂ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.conditions
      (undefinedOnBranchCutsOf rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.body rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.offCutComplex) rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.result
      rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.integrals rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  replace hF := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp [rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F,
    env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "s" [g, h, G, d, e, F] = s at *
  obtain ⟨⟨hsd, hs⟩, hd, he, hg, hh, h1, -, m, hm⟩ := hcs
  have C := TrigAndExpLaws.complexWithHeads E
  have hf := hF.mono fun v h => h.1
  have hcut := hF.mono fun v h => h.2.2
  have hX : IsExponentialBase (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) F :=
    (ExponentialBaseLaws.complex E).lnDefined_of_exponent_deriv_ne_zero ((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt
      (mul_ne_zero he hd) (hf.mono fun v h => h.2.1)
  have hG : IsExponentialBase (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) G :=
    (ExponentialBaseLaws.complex E).lnDefined_of_exponent_deriv_ne_zero ((hasStrictDerivAt_affine f g t).const_mul h).hasDerivAt
      (mul_ne_zero hh hg) (hf.mono fun v h => h.1)
  have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
  have hm' : s = m := ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hm
  have h2 := fun v => Section02_03.exp_pow_int_complex E (Complex.log F * (e * (c + d * v) * s⁻¹)) hm'
  have h4 : ∀ v, Complex.log F * (e * (c + d * v) * s⁻¹) * s = Complex.log F * (e * (c + d * v)) := fun v => by
    field_simp
  have hys : ∀ v, (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow F (e * (c + d * v) * s⁻¹)) s ∧
      (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow F (e * (c + d * v) * s⁻¹)) s =
        (PowerExtension.complexWithHeads E).pow F (e * (c + d * v)) := fun v => by
    rw [(hX.2 _).2, (hX.2 (e * (c + d * v))).2]
    exact ⟨(h2 v).1, (h2 v).2.trans (congrArg _ (h4 v))⟩
  have hq := ((hasStrictDerivAt_affine c d t).const_mul e).mul_const s⁻¹
  have hY := Section02_03.hasDerivAt_exponential_cpow E (p := -(s * (g * h * (FieldInterpretation.complex.withHeadInterpretation E).ln G *
    (d * e * (FieldInterpretation.complex.withHeadInterpretation E).ln F)⁻¹))) hX hq.hasDerivAt hcut.self_of_nhds
  have hGd := hG.hasDerivAt_pow C ((Section02_03.hasDerivAt_affine_complex f g t).const_mul h)
  refine ⟨fun v => s * ((PowerExtension.complexWithHeads E).pow G (h * (f + g * v)) * (PowerExtension.complexWithHeads E).pow
    ((PowerExtension.complexWithHeads E).pow F (e * (c + d * v) * s⁻¹)) (-(s * (g * h * (FieldInterpretation.complex.withHeadInterpretation E).ln G *
      (d * e * (FieldInterpretation.complex.withHeadInterpretation E).ln F)⁻¹)))) * (d * e * (FieldInterpretation.complex.withHeadInterpretation E).ln F)⁻¹,
    _, _, hX.hasStrictDerivAt_pow C hq, ?_, (((hGd.mul hY).const_mul s).mul_const
    (d * e * (FieldInterpretation.complex.withHeadInterpretation E).ln F)⁻¹).congr_deriv ?_, ?_, ?_⟩
  · simp [hX.pow_ne_zero C, hL, he, hd, hs]
  · change s * (_ * (Complex.log G * (h * g)) * _ + _ * (_ * (-(s * (g * h * Complex.log G * (d * e * Complex.log F)⁻¹)) *
      (Complex.log F * (e * d * s⁻¹))))) * _ = 0
    have hL' : Complex.log F ≠ 0 := hL
    field_simp
    ring
  · beta_reduce
    rw [(hys t).2]
    have h0 := Complex.slitPlane_ne_zero hcut.self_of_nhds
    generalize (PowerExtension.complexWithHeads E).pow (a + b * (PowerExtension.complexWithHeads E).pow F (e * (c + d * t))) p = w
    generalize s * (g * h * (FieldInterpretation.complex.withHeadInterpretation E).ln G * (d * e * (FieldInterpretation.complex.withHeadInterpretation E).ln F)⁻¹) = q
    generalize (PowerExtension.complexWithHeads E).pow F (e * (c + d * t) * s⁻¹) = y at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).ln F = L at *
    generalize (PowerExtension.complexWithHeads E).pow G (h * (f + g * t)) = z
    change z * w = s * (z * y ^ (-q)) * (d * e * L)⁻¹ * (y ^ (q + -1) * w * (y * (L * (e * d * s⁻¹))))
    rw [Complex.cpow_neg, Complex.cpow_add _ _ h0, Complex.cpow_neg_one]
    have h3 : y ^ q ≠ 0 := by simp [Complex.cpow_eq_zero_iff, h0]
    field_simp
  · filter_upwards [hf, hcut] with v h h3
    simp only [(hys v).2]
    simp [-mul_inv_rev, h, hys v, hsd, hs, hd, he, hL, hX.1, hG.1, (hX.2 _).1,
      show ∀ p, (PowerExtension.complexWithHeads E).powDefined _ p from fun p => .inl h3]

/-- RUBI 2.3 #95 with a locally constant factor, over ℂ. -/
theorem rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected_holds_off_all_cuts :
    rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.HoldsOffAllCutsWithHeads rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    clear he
    simp [rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F,
      env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
    generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "s" [g, h, G, d, e, F] = s at *
    obtain ⟨⟨hsd, hs⟩, hd, he, hg, hh, h1, -, m, hm⟩ := hcs
    have hq := fun v => ((Section02_03.hasDerivAt_affine_complex c d v).const_mul e).mul_const s⁻¹
    have hX : IsExponentialBase (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) F :=
      (ExponentialBaseLaws.complex E).lnDefined_of_exponent_deriv_ne_zero ((hasStrictDerivAt_affine c d t).const_mul e).hasDerivAt
        (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)
    have hL := (ExponentialBaseLaws.complex E).ln_ne _ hX.1 h1
    exact ⟨.of_forall fun v => ⟨⟨hsd, .inl hs⟩, (hX.2 _).1⟩, _, .of_forall fun v =>
      ⟨hX.hasDerivAt_pow (TrigAndExpLaws.complexWithHeads E) (hq v), mul_ne_zero (hX.pow_ne_zero (TrigAndExpLaws.complexWithHeads E) _)
        (mul_ne_zero hL (mul_ne_zero (mul_ne_zero he hd) (inv_ne_zero hs)))⟩⟩
  · exact rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected_holds_complex_with_heads_aux E

open OSR.Calculus in
/-- `rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.withConstantsOffCut with id := "integration.rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.heads

theorem rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrectedWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected.heads]) rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionCorrected_holds_off_all_cuts

end OSR.Rubi
