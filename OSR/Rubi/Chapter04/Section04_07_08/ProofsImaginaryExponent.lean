module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedImaginaryExponent
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ImaginaryLogarithmFactor
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.7.8: powers of a sine or cosine of `a + b ln x`, with a locally constant factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.sin (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_zero E (k := Complex.I / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.sin (d * (a + b * Complex.log v)))
      (.of_forall fun v => sin_eq_one_sub_exp_sq_mul_exp_neg _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = Complex.sin (d * (a + b * Complex.log t)) ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.cos (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_zero E (k := 1 / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.cos (d * (a + b * Complex.log v)))
      (.of_forall fun v => cos_eq_one_add_exp_sq_mul_exp_neg _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = Complex.cos (d * (a + b * Complex.log t)) ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨hem, hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.sin (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_zero E (k := Complex.I / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.sin (d * (a + b * Complex.log v)))
      (.of_forall fun v => sin_eq_one_sub_exp_sq_mul_exp_neg _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = (e * t) ^ m * (Complex.sin (d * (a + b * Complex.log t)) ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨hem, hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.cos (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_zero E (k := 1 / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.cos (d * (a + b * Complex.log v)))
      (.of_forall fun v => cos_eq_one_add_exp_sq_mul_exp_neg _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = (e * t) ^ m * (Complex.cos (d * (a + b * Complex.log t)) ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).fn UnaryOperation.sec u = (Complex.cos u)⁻¹ := fc.sec_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq E (k := 1 / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (cos_eq_one_add_exp_sq_mul_exp_neg _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * (t ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p)⁻¹) = (Complex.cos (d * (a + b * Complex.log t)))⁻¹ ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).fn UnaryOperation.csc u = (Complex.sin u)⁻¹ := fc.csc_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq E (k := Complex.I / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (sin_eq_one_sub_exp_sq_mul_exp_neg _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * (t ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p)⁻¹) = (Complex.sin (d * (a + b * Complex.log t)))⁻¹ ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨hem, ⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).fn UnaryOperation.sec u = (Complex.cos u)⁻¹ := fc.sec_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq E (k := 1 / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (cos_eq_one_add_exp_sq_mul_exp_neg _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * t ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p)⁻¹) = (e * t) ^ m * ((Complex.cos (d * (a + b * Complex.log t)))⁻¹ ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex := by
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExtension.complexWithHeads E).powDefined v q := fun q => .inl h
    simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_exp_imaginary_log_sq _ _ _ h]
    simp [evalWithPowers, evalArgumentsWithPowers, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_branch_cuts_thin_complex E hE, ?_⟩⟩
  have hι : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF' hcs
  simp [rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExtension.complexWithHeads E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv]; ring
  obtain ⟨hem, ⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (FieldInterpretation.complex.withHeadInterpretation E).fn UnaryOperation.csc u = (Complex.sin u)⁻¹ := fc.csc_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExtension.complexWithHeads E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq E (k := Complex.I / 2) (hasDerivAt_one_add_mul_exp_imaginary_log_sq (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (sin_eq_one_sub_exp_sq_mul_exp_neg _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq_exp_mul_exp_log a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * t ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p)⁻¹) = (e * t) ^ m * ((Complex.sin (d * (a + b * Complex.log t)))⁻¹ ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

end OSR.Rubi
