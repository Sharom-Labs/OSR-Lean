module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules023To092
public import OSR.Toolkit.BranchCutLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ArctanPolyLog
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SqrtRatioCut

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md)

The inverse tangent over `√(d + e x²)`, over ℂ off the branch cuts. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 5.3.4 #18 off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.heads) :
    AntiderivativeHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.conditions rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.body rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.result := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.heads]))
  have R := SqrtRatioDerivativeLaws.complex_away_from_log_cut E pl
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hr, hq⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
    h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := Complex.I * c) K hd (by linear_combination he + c ^ 2 * d * Complex.I_sq) hr hq
  have key : ∀ v, (complexAwayFromLogCut E).root (1 + Complex.I * c * v) 2 *
      ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2)⁻¹ = sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * v) :=
    fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 := ho.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
    ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2) (-1)) h.2.2
  have key' : ∀ v, Complex.I * (complexAwayFromLogCut E).root (1 + Complex.I * c * v) 2 *
      ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2)⁻¹ =
        Complex.I * sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * v) := fun v => by rw [mul_assoc, key]
  simp only [key, key'] at *
  have h4 := ho.mono fun _ h => (R.arctan _ h).1
  have h5 := ho.mono fun _ h => (R.arctan _ h).2.2.1
  have h6 := ho.mono fun _ h => (R.arctan _ h).2.2.2.1
  have hk : ¬c = 0 ∧ ¬(complexAwayFromLogCut E).root d 2 = 0 ∨
    (powerAwayFromLogCut E).powDefined (c * (complexAwayFromLogCut E).root d 2) (-1) := .inl ⟨hc, r2⟩
  obtain ⟨H1, H2⟩ := R.hasDerivAt_arctan_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds
  have H3 := (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.congr_deriv
    (g' := -(c * (1 - (Complex.I * c * t) ^ 2)⁻¹)) (by
      rw [show 1 - (Complex.I * c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by
        linear_combination -(c ^ 2 * t ^ 2) * Complex.I_sq])
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * Complex.I * (((complexAwayFromLogCut E).root d 2)⁻¹ * c⁻¹)))).fun_add
    (H2.const_mul (-(Complex.I * b * (((complexAwayFromLogCut E).root d 2)⁻¹ * c⁻¹))))).congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((complexAwayFromLogCut E).root d 2)]
  generalize (1 - (Complex.I * c * t) ^ 2)⁻¹ = W
  generalize ((complexAwayFromLogCut E).root (1 + Complex.I * c * t) 2 *
    (complexAwayFromLogCut E).root (1 + -(Complex.I * c * t)) 2)⁻¹ = V
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(Complex.I ^ 2 * (a + b * (complexAwayFromLogCut E).arctan (t⁻¹ * c⁻¹)) *
      ((complexAwayFromLogCut E).root d 2)⁻¹ * V) + 2 * Complex.I * ((complexAwayFromLogCut E).root d 2)⁻¹ * b * W *
        (complexAwayFromLogCut E).arctan (sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * t)) * (1 + Complex.I ^ 2)) * hcc +
    (2 * Complex.I * ((complexAwayFromLogCut E).root d 2)⁻¹ * b * W *
        (complexAwayFromLogCut E).arctan (sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * t)) -
      (a + b * (complexAwayFromLogCut E).arctan (t⁻¹ * c⁻¹)) * ((complexAwayFromLogCut E).root d 2)⁻¹ * V) * Complex.I_sq

/-- RUBI 5.3.4 #18, over ℂ off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.heads rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨⟨hx, -⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
        h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
      subst he
      exact ⟨hx0.mono fun v h => by simp [DefinedWithPowers, evalWithPowers, hc, h],
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩)
    fun _ hE => rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #84 off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads) :
    AntiderivativeHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.conditions rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.body rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.result := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]))
  have R := SqrtRatioDerivativeLaws.complex_away_from_log_cut E pl
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]) hE
  intro env hcs t hF
  simp [rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hr, hq0⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
    h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hq : ∀ᶠ v in 𝓝 t, ¬(complexAwayFromLogCut E).root (d + e * v ^ 2) 2 = 0 ∨
      (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).root (d + e * v ^ 2) 2) (-1) :=
    hq0.mono fun v h => .inl (h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h))
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := Complex.I * c) K hd (by linear_combination he + c ^ 2 * d * Complex.I_sq) hr hq
  have key : ∀ v, (complexAwayFromLogCut E).root (1 + Complex.I * c * v) 2 *
      ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2)⁻¹ = sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * v) :=
    fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 := ho.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
    ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2) (-1)) h.2.2
  simp only [key] at *
  have h7 : ∀ᶠ v in 𝓝 t, ArctanhDefinedAtSqrtRatio (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane (Complex.I * c * v) := by
    filter_upwards [ho, hA, hx0] with v g1 g2 g3
    refine arctanhDefinedAtSqrtRatio_complexAwayFromLogCut pl g1 ?_ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) g3)
    have h := one_add_I_mul_mem_slitPlane (z := v⁻¹ * c⁻¹) g2
    rwa [show (-(Complex.I * c * v))⁻¹ = Complex.I * (v⁻¹ * c⁻¹) by
      rw [← neg_mul, ← neg_mul, mul_inv, mul_inv, inv_neg, Complex.inv_I]; ring]
  have h4 := h7.mono fun _ h => h.1
  have h5 := h7.mono fun _ h => h.2.1
  have h6 := h7.mono fun _ h => h.2.2.1
  have hk : ¬(complexAwayFromLogCut E).root d 2 = 0 ∨ (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).root d 2) (-1) := .inl r2
  obtain ⟨H1, H2⟩ := ArctanhDefinedAtSqrtRatio.hasDerivAt_arctanh_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds h7.self_of_nhds
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) hx0.self_of_nhds)
  have H3 := (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.congr_deriv
    (g' := -(c * (1 - (Complex.I * c * t) ^ 2)⁻¹)) (by
      rw [show 1 - (Complex.I * c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by
        linear_combination -(c ^ 2 * t ^ 2) * Complex.I_sq])
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul (-(2 * ((complexAwayFromLogCut E).root d 2)⁻¹))).fun_add
    (H2.const_mul (-(Complex.I * b * ((complexAwayFromLogCut E).root d 2)⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((complexAwayFromLogCut E).root d 2)]
  generalize (1 - (Complex.I * c * t) ^ 2)⁻¹ = W
  linear_combination 2 * b * c * W * ((complexAwayFromLogCut E).root d 2)⁻¹ *
    (complexAwayFromLogCut E).fn .arctanh (sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * t)) * Complex.I_sq

/-- RUBI 5.3.4 #84, over ℂ off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨⟨hx, -⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
        h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
      subst he
      exact ⟨hx0.mono fun v h => by simp [DefinedWithPowers, evalWithPowers, hc, h],
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩)
    fun _ hE => rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex_away_from_log_cut hE

/-- RUBI 5.3.4 #83 off the branch cut of the arctangent and off the segment where `PolyLog[2, y]` has no value. -/
theorem rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.offCutComplex,
      evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.result)
        (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.body) t := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]))
  have R := SqrtRatioDerivativeLaws.complex_away_from_log_cut E pl
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]) hE
  simp [rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2, K.pow_neg_one,
    K.pow_two] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨hA, hr, hq0⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hq0.mono fun v h =>
    h.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
  have hq : ∀ᶠ v in 𝓝 t, ¬(complexAwayFromLogCut E).root (d + e * v ^ 2) 2 = 0 ∨
      (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).root (d + e * v ^ 2) 2) (-1) :=
    hq0.mono fun v h => .inl (h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h))
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := Complex.I * c) K hd (by linear_combination he + c ^ 2 * d * Complex.I_sq) hr hq
  have key : ∀ v, (complexAwayFromLogCut E).root (1 + Complex.I * c * v) 2 *
      ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2)⁻¹ = sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * v) :=
    fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 := ho.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
    ((complexAwayFromLogCut E).root (1 + -(Complex.I * c * v)) 2) (-1)) h.2.2
  simp only [key] at *
  have h7 : ∀ᶠ v in 𝓝 t, ArctanhDefinedAtSqrtRatio (complexAwayFromLogCut E) Heads.complexPolyLog Heads.polyLogPlane (Complex.I * c * v) := by
    filter_upwards [ho, hcut.2, hx0] with v g1 g2 g3
    refine arctanhDefinedAtSqrtRatio_complexAwayFromLogCut pl g1 ?_ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) g3)
    rw [show (-(Complex.I * c * v))⁻¹ = Complex.I * (v⁻¹ * c⁻¹) by
      rw [← neg_mul, ← neg_mul, mul_inv, mul_inv, inv_neg, Complex.inv_I]; ring]
    exact g2
  have h4 := h7.mono fun _ h => h.1
  have h5 := h7.mono fun _ h => h.2.1
  have h6 := h7.mono fun _ h => h.2.2.1
  have hk : ¬(complexAwayFromLogCut E).root d 2 = 0 ∨ (powerAwayFromLogCut E).powDefined ((complexAwayFromLogCut E).root d 2) (-1) := .inl r2
  obtain ⟨H1, H2⟩ := ArctanhDefinedAtSqrtRatio.hasDerivAt_arctanh_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds h7.self_of_nhds
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) hx0.self_of_nhds)
  have H3 := (arctan_mul_deriv A hA.self_of_nhds).2.congr_deriv
    (g' := c * (1 - (Complex.I * c * t) ^ 2)⁻¹) (by
      rw [show 1 - (Complex.I * c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by
        linear_combination -(c ^ 2 * t ^ 2) * Complex.I_sq])
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul (-(2 * ((complexAwayFromLogCut E).root d 2)⁻¹))).fun_add
    (H2.const_mul (Complex.I * b * ((complexAwayFromLogCut E).root d 2)⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((complexAwayFromLogCut E).root d 2)]
  generalize (1 - (Complex.I * c * t) ^ 2)⁻¹ = W
  linear_combination -(2 * b * c * W * ((complexAwayFromLogCut E).root d 2)⁻¹ *
    (complexAwayFromLogCut E).fn .arctanh (sqrtRatio (complexAwayFromLogCut E) (Complex.I * c * t))) * Complex.I_sq

/-- RUBI 5.3.4 #83, over ℂ off the branch cut of the arctangent and off the segment where `PolyLog[2, y]` has no value. -/
theorem rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨-, -, hq0⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hq0.mono fun v h =>
        h.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩
      exact ⟨hx0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, hc, h],
        (hasNonzeroDerivativeNear_one_add_mul_inv Complex.I_ne_zero hc hx0).congr fun v => by
          simp [evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, K.pow_neg_one]⟩)
    fun _ hE env hcs t hF hcut => rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand hE env hcs t hF hcut

end

end OSR.Rubi
