module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedExponentialFactors
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ImaginaryLogarithmFactor
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.7.7: a locally constant factor made of exponentials -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

theorem rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd]
  · have h := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (Complex.I)).const_mul 2).cexp.const_mul (1)).const_add (-1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalWithPowers, evalArgumentsWithPowers, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.result rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_07Rule009ExpTimesSinPowerRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, Complex.sin (d + e * v) = -Complex.I / 2 * (-1 + Complex.exp (2 * Complex.I * (d + e * v))) * Complex.exp (-(Complex.I * (d + e * v))) := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (2 * Complex.I * (d + e * v)) = Complex.exp (Complex.I * (d + e * v)) * Complex.exp (Complex.I * (d + e * v)) := by
      rw [← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [Complex.exp_neg]
    skip
    rw [Complex.sin, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => -1 + Complex.exp (2 * Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => -1 + Complex.exp (2 * Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => Complex.I * (d + e * v)) _ t := (show DifferentiableAt ℂ (fun v => Complex.I * (d + e * v)) t by fun_prop).hasDerivAt
  have key := hasDerivAt_exponential_quotient_zero E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (Complex.I * p * (d + e * x)) = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (Complex.exp (Complex.I * p * (d + e * x))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (-1 + Complex.exp (2 * Complex.I * (d + e * v))) p) (-1))
  have hw1 : (-1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (Complex.I * p * (d + e * t))
  refine ⟨⟨⟨hF1, hwp⟩, he⟩, fun Φ hΦ => ⟨⟨hF2, hwp, hwn'⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (Complex.I * (d + e * t)) = Complex.I * p * (d + e * t) by ring]
    generalize Complex.exp (Complex.I * p * (d + e * t)) = z at *
    generalize (-1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (Complex.I * (d + e * v)) = Complex.I * p * (d + e * v) by ring]
    ring

theorem rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd]
  · have h := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (Complex.I)).const_mul 2).cexp.const_mul (1)).const_add (1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalWithPowers, evalArgumentsWithPowers, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.heads rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.result rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_07Rule010ExpTimesCosPowerRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, Complex.cos (d + e * v) = 1 / 2 * (1 + Complex.exp (2 * Complex.I * (d + e * v))) * Complex.exp (-(Complex.I * (d + e * v))) := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (2 * Complex.I * (d + e * v)) = Complex.exp (Complex.I * (d + e * v)) * Complex.exp (Complex.I * (d + e * v)) := by
      rw [← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [Complex.exp_neg]
    skip
    rw [Complex.cos, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => Complex.I * (d + e * v)) _ t := (show DifferentiableAt ℂ (fun v => Complex.I * (d + e * v)) t by fun_prop).hasDerivAt
  have key := hasDerivAt_exponential_quotient_zero E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (Complex.I * p * (d + e * x)) = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (Complex.exp (Complex.I * p * (d + e * x))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (1 + Complex.exp (2 * Complex.I * (d + e * v))) p) (-1))
  have hw1 : (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (Complex.I * p * (d + e * t))
  refine ⟨⟨⟨hF1, hwp⟩, he⟩, fun Φ hΦ => ⟨⟨hF2, hwp, hwn'⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (Complex.I * (d + e * t)) = Complex.I * p * (d + e * t) by ring]
    generalize Complex.exp (Complex.I * p * (d + e * t)) = z at *
    generalize (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (Complex.I * (d + e * v)) = Complex.I * p * (d + e * v) by ring]
    ring

theorem rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd]
  · have h := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (Complex.I)).const_mul 2).cexp.const_mul (1)).const_add (1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalWithPowers, evalArgumentsWithPowers, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.heads rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.result rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_07Rule025ExpTimesSecPowerRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hFf, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).fn .sec (d + e * v) = (1 / 2 * (1 + Complex.exp (2 * Complex.I * (d + e * v))) * Complex.exp (-(Complex.I * (d + e * v))))⁻¹ := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (2 * Complex.I * (d + e * v)) = Complex.exp (Complex.I * (d + e * v)) * Complex.exp (Complex.I * (d + e * v)) := by
      rw [← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [Complex.exp_neg]
    rw [fc.sec_eq]
    congr 1
    change Complex.cos _ = _
    rw [Complex.cos, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => Complex.I * (d + e * v)) _ t := (show DifferentiableAt ℂ (fun v => Complex.I * (d + e * v)) t by fun_prop).hasDerivAt
  have key := hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (Complex.I * p * (d + e * x)) = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (Complex.exp (Complex.I * p * (d + e * x))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (1 + Complex.exp (2 * Complex.I * (d + e * v))) p) (-1))
  have hw1 : (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (Complex.I * p * (d + e * t))
  refine ⟨⟨hF1, hwp, hwn'⟩, fun Φ hΦ => ⟨⟨⟨hwp, hFf, hF2⟩, he⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (Complex.I * (d + e * t)) = Complex.I * p * (d + e * t) by ring]
    generalize Complex.exp (Complex.I * p * (d + e * t)) = z at *
    generalize (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (Complex.I * (d + e * v)) = Complex.I * p * (d + e * v) by ring]
    ring

theorem rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd]
  · have h := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (-Complex.I)).const_mul 2).cexp.const_mul (-1)).const_add (1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalWithPowers, evalArgumentsWithPowers, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.body rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.result rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_07Rule026ExpTimesCscPowerRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hFf, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (d + e * v) = (-Complex.I / 2 * (1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) * Complex.exp (-(-(Complex.I * (d + e * v)))))⁻¹ := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (-(2 * Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ * (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(-(Complex.I * (d + e * v)))) = Complex.exp (Complex.I * (d + e * v)) := by
      rw [neg_neg]
    rw [fc.csc_eq]
    congr 1
    change Complex.sin _ = _
    rw [Complex.sin, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => 1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) _ t := (show DifferentiableAt ℂ (fun v => 1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => -(Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => -(Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have key := hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (-(Complex.I * p * (d + e * x))) = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (Complex.exp (-(Complex.I * p * (d + e * x)))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) p) (-1))
  have hw1 : (1 + -Complex.exp (-(2 * Complex.I * (d + e * t)))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (-(Complex.I * p * (d + e * t)))
  refine ⟨⟨hF1, hwp, hwn'⟩, fun Φ hΦ => ⟨⟨⟨hwp, hFf, hF2⟩, he⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (-(Complex.I * (d + e * t))) = -(Complex.I * p * (d + e * t)) by ring]
    generalize Complex.exp (-(Complex.I * p * (d + e * t))) = z at *
    generalize (1 + -Complex.exp (-(2 * Complex.I * (d + e * t)))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (-(Complex.I * (d + e * v))) = -(Complex.I * p * (d + e * v)) by ring]
    ring

end OSR.Rubi
