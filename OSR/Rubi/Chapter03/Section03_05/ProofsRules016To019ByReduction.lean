module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `ln (d + e x + f √(a + b x + c x^2))` for `e^2 = c f^2` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {a b c d e f s t : 𝕜}

/-- The product of the numerator of the derivative and the denominator of the new integral. -/
theorem Section03_05.linear_add_sqrt_derivative_product_identity (h : e ^ 2 + -(c * f ^ 2) = 0) (hs : s ^ 2 = a + b * t + c * t ^ 2) :
    (2 * e * s + f * (b + 2 * c * t)) *
        ((2 * d * e + -(b * f ^ 2)) * s + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t))) =
      -(f ^ 2 * (b ^ 2 + -(4 * a * c)) * (d + e * t + f * s)) := by
  linear_combination -(2 * e * (b * f ^ 2 - 2 * d * e)) * hs +
    2 * (2 * a * d + 2 * a * f * s + 2 * b * d * t + b * f * s * t + 2 * c * d * t ^ 2) * h

/-- The derivative of `d + e x + f √(a + b x + c x ^ 2)`. -/
theorem Section03_05.hasDerivAt_linear_add_sqrt_quadratic [CharZero 𝕜] (C : SquareRootLaws I) (hq : I.rootDefined (a + b * t + c * t ^ 2) 2)
    (q0 : a + b * t + c * t ^ 2 ≠ 0) : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 ∧
      HasDerivAt (fun x => d + e * x + f * I.root (a + b * x + c * x ^ 2) 2)
        ((2 * e * I.root (a + b * t + c * t ^ 2) 2 + f * (b + 2 * c * t)) * (2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) t := by
  have hs := C.sq _ hq
  have s0 : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := fun h => q0 (by rw [← hs, h]; ring)
  have hd : HasDerivAt (fun x => a + b * x + c * x ^ 2) (b + 2 * c * t) t :=
    ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv
      (by push_cast; ring)
  refine ⟨s0, ((((hasDerivAt_id' t).const_mul e).const_add d).fun_add
    ((hasDerivAt_fun_comp (f := fun x => a + b * x + c * x ^ 2) (C.deriv _ hq q0) hd).const_mul f)).congr_deriv ?_⟩
  generalize I.root (a + b * t + c * t ^ 2) 2 = s at s0
  field_simp

/-- The derivative of the logarithm, and the new denominator, which is not zero. -/
theorem Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic [CharZero 𝕜] (C : SquareRootLaws I) (L : LogDerivativeLaws I) (R : QuadraticRadicandNonzeroLaw I) (h : e ^ 2 + -(c * f ^ 2) = 0)
    (hD : b ^ 2 + -(4 * a * c) ≠ 0) (hf : f ≠ 0)
    (hq : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2)
    (hl : I.lnDefined (d + e * t + f * I.root (a + b * t + c * t ^ 2) 2)) :
    (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) *
        I.root (a + b * t + c * t ^ 2) 2) ≠ 0 ∧
      HasDerivAt (fun x => I.ln (d + e * x + f * I.root (a + b * x + c * x ^ 2) 2))
        (-(f ^ 2 * (b ^ 2 + -(4 * a * c)) * 2⁻¹ * ((2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) +
          -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * I.root (a + b * t + c * t ^ 2) 2))⁻¹)) t := by
  have q0 : a + b * t + c * t ^ 2 ≠ 0 := R.quadratic a b c t hq fun h1 => hD (by linear_combination h1)
  have hs := C.sq _ hq.self_of_nhds
  obtain ⟨s0, hN⟩ := hasDerivAt_linear_add_sqrt_quadratic (d := d) (e := e) (f := f) C hq.self_of_nhds q0
  have hln := hasDerivAt_fun_comp (f := fun x => d + e * x + f * I.root (a + b * x + c * x ^ 2) 2) (L.ln _ hl) hN
  have n0 := L.ln_ne _ hl
  generalize I.root (a + b * t + c * t ^ 2) 2 = s at *
  have hp := linear_add_sqrt_derivative_product_identity (d := d) h hs
  have h3 := right_ne_zero_of_mul (hp ▸ neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) hD) n0))
  have h4 : (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) +
      -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * s) =
        s * ((2 * d * e + -(b * f ^ 2)) * s + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t))) := by
    rw [← hs]; ring
  rw [h4]
  refine ⟨mul_ne_zero s0 h3, hln.congr_deriv ?_⟩
  generalize (2 * d * e + -(b * f ^ 2)) * s + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t)) = M at *
  generalize 2 * e * s + f * (b + 2 * c * t) = N at *
  field_simp
  linear_combination hp

/-- `Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic` for `b = 0`. -/
theorem Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial [CharZero 𝕜] (C : SquareRootLaws I) (L : LogDerivativeLaws I) (R : QuadraticRadicandNonzeroLaw I) (h : e ^ 2 + -(c * f ^ 2) = 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hq : ∀ᶠ v in 𝓝 t, I.rootDefined (a + c * v ^ 2) 2)
    (hl : I.lnDefined (d + e * t + f * I.root (a + c * t ^ 2) 2)) :
    d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * I.root (a + c * t ^ 2) 2 ≠ 0 ∧
      HasDerivAt (fun x => I.ln (d + e * x + f * I.root (a + c * x ^ 2) 2))
        (a * c * f ^ 2 * (d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * I.root (a + c * t ^ 2) 2)⁻¹) t := by
  have h0 : ∀ v : 𝕜, a + 0 * v + c * v ^ 2 = a + c * v ^ 2 := fun v => by ring
  obtain ⟨h1, h2⟩ := hasDerivAt_ln_linear_add_sqrt_quadratic (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) C L R h
    (by simpa using ⟨ha, hc⟩) hf (by simpa only [h0] using hq) (by simpa only [h0] using hl)
  simp only [h0] at h1 h2
  generalize I.root (a + c * t ^ 2) 2 = s at *
  have h3 : (2 * d * e + -(0 * f ^ 2)) * (a + c * t ^ 2) + -(f * (0 * d + -(2 * a * e) + (2 * c * d + -(0 * e)) * t) * s) =
      2 * (d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * s) := by ring
  rw [h3] at h1 h2
  have h4 := right_ne_zero_of_mul h1
  refine ⟨h4, h2.congr_deriv ?_⟩
  field_simp
  ring

/-- `d + e x + f √(a + b x + c x ^ 2)` has a nonzero derivative where it is not zero. -/
theorem Section03_05.exists_hasDerivAt_linear_add_sqrt_quadratic_ne_zero [CharZero 𝕜] (C : SquareRootLaws I) (R : QuadraticRadicandNonzeroLaw I) (h : e ^ 2 + -(c * f ^ 2) = 0)
    (hD : b ^ 2 + -(4 * a * c) ≠ 0) (hf : f ≠ 0)
    (hq : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2)
    (h0 : d + e * t + f * I.root (a + b * t + c * t ^ 2) 2 ≠ 0) :
    ∃ s, s ≠ 0 ∧ HasDerivAt (fun x => d + e * x + f * I.root (a + b * x + c * x ^ 2) 2) s t := by
  have q0 : a + b * t + c * t ^ 2 ≠ 0 := R.quadratic a b c t hq fun h1 => hD (by linear_combination h1)
  obtain ⟨s0, hN⟩ := hasDerivAt_linear_add_sqrt_quadratic (d := d) (e := e) (f := f) C hq.self_of_nhds q0
  have hp := linear_add_sqrt_derivative_product_identity (d := d) h (C.sq _ hq.self_of_nhds)
  exact ⟨_, mul_ne_zero (left_ne_zero_of_mul (hp ▸ neg_ne_zero.2
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) hD) h0))) (inv_ne_zero (mul_ne_zero two_ne_zero s0)), hN⟩
end

/-- The laws of the square root do not depend on the logarithm. -/
theorem Section03_05.SquareRootLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : SquareRootLaws (complexAwayFromLogCut E) :=
  let C := SquareRootLaws.complex E
  ⟨C.sq, C.deriv, C.pos, C.pi_mul, C.pi_ne, C.neg_pos⟩

/-- `d + e x + f √(a + b x + c x ^ 2)` is not constant near any point. -/
theorem Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_quadratic {E : HeadInterpretation ℂ} {a b c d e f t : ℂ} (h : e ^ 2 + -(c * f ^ 2) = 0) (hD : b ^ 2 + -(4 * a * c) ≠ 0)
    (hf : f ≠ 0) (hq : ∀ᶠ v in 𝓝 t, (complexAwayFromLogCut E).rootDefined (a + b * v + c * v ^ 2) 2 ∧
      d + e * v + f * (complexAwayFromLogCut E).root (a + b * v + c * v ^ 2) 2 ≠ 0) :
    HasNonzeroDerivativeNear t fun x => d + e * x + f * (complexAwayFromLogCut E).root (a + b * x + c * x ^ 2) 2 := by
  have h1 := (eventually_eventually_nhds.2 hq).mono fun v hv =>
    exists_hasDerivAt_linear_add_sqrt_quadratic_ne_zero (SquareRootLaws.complex_away_from_log_cut E) (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E) h hD hf (hv.mono fun _ h => h.1) hv.self_of_nhds.2
  refine ⟨deriv fun x => d + e * x + f * (complexAwayFromLogCut E).root (a + b * x + c * x ^ 2) 2, nhdsWithin_le_nhds (h1.mono ?_)⟩
  rintro v ⟨s, s0, hs⟩
  rw [hs.deriv]
  exact ⟨hs, s0⟩

/-- `Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_quadratic` for `b = 0`. -/
theorem Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_even_quadratic {E : HeadInterpretation ℂ} {a c d e f t : ℂ} (h : e ^ 2 + -(c * f ^ 2) = 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hf : f ≠ 0) (hq : ∀ᶠ v in 𝓝 t, (complexAwayFromLogCut E).rootDefined (a + c * v ^ 2) 2 ∧
      d + e * v + f * (complexAwayFromLogCut E).root (a + c * v ^ 2) 2 ≠ 0) :
    HasNonzeroDerivativeNear t fun x => d + e * x + f * (complexAwayFromLogCut E).root (a + c * x ^ 2) 2 := by
  have h0 : ∀ v : ℂ, a + 0 * v + c * v ^ 2 = a + c * v ^ 2 := fun v => by ring
  have h1 := hasNonzeroDerivativeNear_linear_add_sqrt_quadratic (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) h (by simpa using ⟨ha, hc⟩) hf
    (by simpa only [h0] using hq)
  simpa only [h0] using h1

/-- RUBI 3.5 #9, over ℝ. -/
theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction_holds_real : rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have C := SquareRootLaws.real E
    have R := QuadraticRadicandNonzeroLaw.realWithHeads E
    simp [rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, hD, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic C L R h hD f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * 2⁻¹))).congr_deriv ?_
    ring⟩

/-- RUBI 3.5 #9, off the branch cut. -/
theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction_holds_complex : rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, hD, f0⟩ := hcs
      refine ⟨hF.mono fun v w => w.1, ?_⟩
      exact Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_quadratic h hD f0 (hF.mono fun v w => ⟨w.1, w.2⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have C := Section03_05.SquareRootLaws.complex_away_from_log_cut E
    have R := QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E
    simp [rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, hD, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic C L R h hD f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * 2⁻¹))).congr_deriv ?_
    ring

/-- Rubi 4.17.3.0, 3.5 #17, over ℝ. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction_holds_real : rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have C := SquareRootLaws.real E
    have R := QuadraticRadicandNonzeroLaw.realWithHeads E
    simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring⟩

/-- Rubi 4.17.3.0, 3.5 #17, off the branch cut. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction_holds_complex : rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, a0, c0, f0⟩ := hcs
      refine ⟨hF.mono fun v w => w.1, ?_⟩
      exact Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_even_quadratic h a0 c0 f0 (hF.mono fun v w => ⟨w.1, w.2⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have C := Section03_05.SquareRootLaws.complex_away_from_log_cut E
    have R := QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E
    simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring

/-- RUBI 3.5 #10, over ℝ. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy_holds_real : rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have C := SquareRootLaws.real E
    have R := QuadraticRadicandNonzeroLaw.realWithHeads E
    simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring⟩

/-- RUBI 3.5 #10, off the branch cut. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, a0, c0, f0⟩ := hcs
      refine ⟨hF.mono fun v w => w.1, ?_⟩
      exact Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_even_quadratic h a0 c0 f0 (hF.mono fun v w => ⟨w.1, w.2⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have C := Section03_05.SquareRootLaws.complex_away_from_log_cut E
    have R := QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E
    simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring

/-- RUBI 3.5 #11, over ℝ. -/
theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction_holds_real : rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have C := SquareRootLaws.real E
    have R := QuadraticRadicandNonzeroLaw.realWithHeads E
    simp [rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, hD, m1, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic C L R h hD f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined (g * v) m → (PowerExtension.realWithHeads E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (PowerExtension.realWithHeads E).pow (g * t) (m + 1) = (PowerExtension.realWithHeads E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (PowerExtension.realWithHeads E).pow (g * v) (m + 1)) (g * (m + 1) * (PowerExtension.realWithHeads E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * (2 * g * (m + 1))⁻¹))).congr_deriv ?_
    rw [h1]
    generalize hM : (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * t + c * t ^ 2) 2) = M at *
    field_simp
    ring⟩

/-- RUBI 3.5 #11, off the branch cut. -/
theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction_holds_complex : rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, hD, m1, f0, g0⟩ := hcs
      refine ⟨hF.mono fun v w => w.2.1, ?_⟩
      exact Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_quadratic h hD f0 (hF.mono fun v w => ⟨w.2.1, w.2.2⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have C := Section03_05.SquareRootLaws.complex_away_from_log_cut E
    have R := QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E
    simp [rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, hD, m1, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic C L R h hD f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined (g * v) m → (powerAwayFromLogCut E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (powerAwayFromLogCut E).pow (g * t) (m + 1) = (powerAwayFromLogCut E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (powerAwayFromLogCut E).pow (g * v) (m + 1)) (g * (m + 1) * (powerAwayFromLogCut E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * (2 * g * (m + 1))⁻¹))).congr_deriv ?_
    rw [h1]
    generalize hM : (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * (complexAwayFromLogCut E).root (a + b * t + c * t ^ 2) 2) = M at *
    field_simp
    ring

/-- Rubi 4.17.3.0, 3.5 #19, over ℝ. -/
theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction_holds_real : rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have C := SquareRootLaws.real E
    have R := QuadraticRadicandNonzeroLaw.realWithHeads E
    simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined (g * v) m → (PowerExtension.realWithHeads E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (PowerExtension.realWithHeads E).pow (g * t) (m + 1) = (PowerExtension.realWithHeads E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (PowerExtension.realWithHeads E).pow (g * v) (m + 1)) (g * (m + 1) * (PowerExtension.realWithHeads E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (FieldInterpretation.real.withHeadInterpretation E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring⟩

/-- Rubi 4.17.3.0, 3.5 #19, off the branch cut. -/
theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction_holds_complex : rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
      refine ⟨hF.mono fun v w => w.2.1, ?_⟩
      exact Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_even_quadratic h a0 c0 f0 (hF.mono fun v w => ⟨w.2.1, w.2.2⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have C := Section03_05.SquareRootLaws.complex_away_from_log_cut E
    have R := QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E
    simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined (g * v) m → (powerAwayFromLogCut E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (powerAwayFromLogCut E).pow (g * t) (m + 1) = (powerAwayFromLogCut E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (powerAwayFromLogCut E).pow (g * v) (m + 1)) (g * (m + 1) * (powerAwayFromLogCut E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (complexAwayFromLogCut E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring

/-- RUBI 3.5 #12, over ℝ. -/
theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy_holds_real : rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    have C := SquareRootLaws.real E
    have R := QuadraticRadicandNonzeroLaw.realWithHeads E
    simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined (g * v) m → (PowerExtension.realWithHeads E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (PowerExtension.realWithHeads E).pow (g * t) (m + 1) = (PowerExtension.realWithHeads E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (PowerExtension.realWithHeads E).pow (g * v) (m + 1)) (g * (m + 1) * (PowerExtension.realWithHeads E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (FieldInterpretation.real.withHeadInterpretation E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring⟩

/-- RUBI 3.5 #12, off the branch cut. -/
theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
      refine ⟨hF.mono fun v w => w.2.1, ?_⟩
      exact Section03_05.hasNonzeroDerivativeNear_linear_add_sqrt_even_quadratic h a0 c0 f0 (hF.mono fun v w => ⟨w.2.1, w.2.2⟩)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have C := Section03_05.SquareRootLaws.complex_away_from_log_cut E
    have R := QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E
    simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      Section03_05.hasDerivAt_ln_linear_add_sqrt_quadratic_binomial C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined (g * v) m → (powerAwayFromLogCut E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (powerAwayFromLogCut E).pow (g * t) (m + 1) = (powerAwayFromLogCut E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (powerAwayFromLogCut E).pow (g * v) (m + 1)) (g * (m + 1) * (powerAwayFromLogCut E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (complexAwayFromLogCut E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring

end OSR.Rubi
