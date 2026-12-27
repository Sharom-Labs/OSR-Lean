module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules005To008
public import OSR.Toolkit.BranchCutLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ArctanLinear
import OSR.Toolkit.ArctanPolyLog
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: proofs (core v2 layout, docs/core-v2.md)

`(a + b f)^n/(d + e x)` over ℂ off the branch cuts, where `f` is `arctan(c x)` or `arctan(1/(c x))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 5.3.3 #5 off the branch cuts. -/
theorem rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm_result_hasDerivAt_integrand {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.offCutComplex,
      evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.result)
        (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.body) t := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.heads]))
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.heads]) hE
  simp [rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨hA, hq⟩ := hF
  have W2 := hcut.2
  have D := hA.mono fun v h => (arctan_mul_deriv A h).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have W1 : ∀ᶠ v in 𝓝 t, 2 * (1 + -(Complex.I * c * v))⁻¹ ∈ Complex.slitPlane := (hA.and D).mono fun v h => by
    have h1 := two_div_mem_slitPlane h.1 (by simpa only [mul_assoc] using (one_sub_and_one_add_I_mul_ne_zero h.2).1)
    simpa only [mul_assoc] using h1
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf := (arctan_mul_deriv A hA.self_of_nhds).2
  have w1 := hasDerivAt_two_div_one_sub_I_mul D.self_of_nhds h0.self_of_nhds
  have w2 := hasDerivAt_linear_ratio_arctan_log_argument (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := one_sub_linear_ratio_arctan_log_argument_ne_zero (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_linear_ln_derivative_sub_eq (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.hasDerivAt_linear_arctan_sq_mul_ln (a := a) (b := b) hf w1 (one_sub_two_div_one_sub_I_mul_ne_zero D.self_of_nhds) P1.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.hasDerivAt_linear_arctan_sq_mul_ln (a := a) (b := b) hf w2 n2 P2.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #5, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.heads rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨hA, -⟩ := hF
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := hA.mono fun v h h1 =>
        one_add_sq_ne h (by linear_combination h1)
      have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h, hk],
        (HasNonzeroDerivativeNear.mul_inv_linear (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm_result_hasDerivAt_integrand hE env hcs t hF hcut

/-- RUBI 5.3.3 #6 off the branch cuts. -/
theorem rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm_result_hasDerivAt_integrand {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.offCutComplex,
      evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.result)
        (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.body) t := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.heads]))
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.heads]) hE
  simp [rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hq⟩ := hF
  obtain ⟨-, W1, W2⟩ : _ ∧ _ ∧ _ := by simpa only [eventually_and] using hcut
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have D := (hx0.and hA).mono fun v h => (arctan_inv_mul_deriv A hc h.1 h.2).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf : HasDerivAt (fun v => -(complexAwayFromLogCut E).arctan (v⁻¹ * c⁻¹)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.fun_neg.congr_deriv (neg_neg _)
  have w1 := hasDerivAt_two_div_one_sub_I_mul D.self_of_nhds h0.self_of_nhds
  have w2 := hasDerivAt_linear_ratio_arctan_log_argument (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := one_sub_linear_ratio_arctan_log_argument_ne_zero (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_linear_ln_derivative_sub_eq (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.hasDerivAt_linear_arctan_sq_mul_ln (a := a) (b := -b) hf w1 (one_sub_two_div_one_sub_I_mul_ne_zero D.self_of_nhds) P1.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.hasDerivAt_linear_arctan_sq_mul_ln (a := a) (b := -b) hf w2 n2 P2.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  simp only [neg_mul_neg] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #6, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.heads rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨⟨hx, hA⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
        right_ne_zero_of_mul (K.ne_zero _ _ h)
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := (hx0.and hA).mono fun v h h1 =>
        one_add_sq_ne h.2 (by have := h.1; field_simp; linear_combination h1)
      have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩
      · exact ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h],
        (HasNonzeroDerivativeNear.mul_inv_linear (a := 2) (b := 0) (c := 1) (d := -(Complex.I * env "c")) (by simp [hc])
          (h0.mono fun v h => by simpa only [neg_mul] using h)).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h, hk],
        (HasNonzeroDerivativeNear.mul_inv_linear (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm_result_hasDerivAt_integrand hE env hcs t hF hcut

/-- RUBI 5.3.3 #7 off the branch cuts. -/
theorem rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm_result_hasDerivAt_integrand {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.offCutComplex,
      evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.result)
        (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.body) t := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.heads]))
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.heads]) hE
  simp [rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨hA, hq⟩ := hF
  have W2 := hcut.2
  have D := hA.mono fun v h => (arctan_mul_deriv A h).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have W1 : ∀ᶠ v in 𝓝 t, 2 * (1 + -(Complex.I * c * v))⁻¹ ∈ Complex.slitPlane := (hA.and D).mono fun v h => by
    have h1 := two_div_mem_slitPlane h.1 (by simpa only [mul_assoc] using (one_sub_and_one_add_I_mul_ne_zero h.2).1)
    simpa only [mul_assoc] using h1
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf := (arctan_mul_deriv A hA.self_of_nhds).2
  have w1 := hasDerivAt_two_div_one_sub_I_mul D.self_of_nhds h0.self_of_nhds
  have w2 := hasDerivAt_linear_ratio_arctan_log_argument (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := one_sub_linear_ratio_arctan_log_argument_ne_zero (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_linear_ln_derivative_sub_eq (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.hasDerivAt_linear_arctan_cube_mul_ln (a := a) (b := b) hf w1 (one_sub_two_div_one_sub_I_mul_ne_zero D.self_of_nhds) P1.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.hasDerivAt_linear_arctan_cube_mul_ln (a := a) (b := b) hf w2 n2 P2.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #7, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.heads rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨hA, -⟩ := hF
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := hA.mono fun v h h1 =>
        one_add_sq_ne h (by linear_combination h1)
      have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
        (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h, hk],
        (HasNonzeroDerivativeNear.mul_inv_linear (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm_result_hasDerivAt_integrand hE env hcs t hF hcut

/-- RUBI 5.3.3 #8 off the branch cuts. -/
theorem rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm_result_hasDerivAt_integrand {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.offCutComplex,
      evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.result)
        (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.body) t := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.heads]))
  have hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.heads]) hE
  simp [rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hq⟩ := hF
  obtain ⟨-, W1, W2⟩ : _ ∧ _ ∧ _ := by simpa only [eventually_and] using hcut
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have D := (hx0.and hA).mono fun v h => (arctan_inv_mul_deriv A hc h.1 h.2).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf : HasDerivAt (fun v => -(complexAwayFromLogCut E).arctan (v⁻¹ * c⁻¹)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.fun_neg.congr_deriv (neg_neg _)
  have w1 := hasDerivAt_two_div_one_sub_I_mul D.self_of_nhds h0.self_of_nhds
  have w2 := hasDerivAt_linear_ratio_arctan_log_argument (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := one_sub_linear_ratio_arctan_log_argument_ne_zero (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_linear_ln_derivative_sub_eq (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.hasDerivAt_linear_arctan_cube_mul_ln (a := a) (b := -b) hf w1 (one_sub_two_div_one_sub_I_mul_ne_zero D.self_of_nhds) P1.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.hasDerivAt_linear_arctan_cube_mul_ln (a := a) (b := -b) hf w2 n2 P2.self_of_nhds
    (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  simp only [neg_mul_neg] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (powerAwayFromLogCut E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #8, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.heads rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨⟨hx, hA⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
        right_ne_zero_of_mul (K.ne_zero _ _ h)
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := (hx0.and hA).mono fun v h h1 =>
        one_add_sq_ne h.2 (by have := h.1; field_simp; linear_combination h1)
      have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
        (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩
      · exact ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h],
        (HasNonzeroDerivativeNear.mul_inv_linear (a := 2) (b := 0) (c := 1) (d := -(Complex.I * env "c")) (by simp [hc])
          (h0.mono fun v h => by simpa only [neg_mul] using h)).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h, hk],
        (HasNonzeroDerivativeNear.mul_inv_linear (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm_result_hasDerivAt_integrand hE env hcs t hF hcut

end

end OSR.Rubi
