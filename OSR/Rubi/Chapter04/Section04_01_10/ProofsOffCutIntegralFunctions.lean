module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedOffCutIntegralFunctions
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Rubi section 4.1.10: CosIntegral and CoshIntegral, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.conditions rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.body rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts]; try tauto,
    (((HasNonzeroDerivativeNear.var t).const_mul (show env "f" ≠ 0 by tauto)).const_add (env "e" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹)).congr fun v => by slope_values [rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts]; try ring⟩

theorem rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.heads rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.body rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have ci := Section08_04.cosIntegral_derivativeLaws_complex (fun h hh => hE h (by simp [rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts.heads] at hh ⊢; simp [hh]))
  simp [rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ci.head, ci.dom, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, f0, d0⟩ := hcs
  have hz := hC.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) + f * x) _ t := ((hasDerivAt_id' t).const_mul f).const_add (e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹))
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) + f * x) t) from hG) hA
  refine ⟨⟨hC, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have e1 : (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * t) = Complex.cos (e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) + f * t) := by
    show Complex.sin (e + f * t) = Complex.cos (e + -((Real.pi : ℂ) * 2⁻¹) + f * t)
    rw [show e + -((Real.pi : ℂ) * 2⁻¹) + f * t = e + f * t - Real.pi / 2 by ring, Complex.cos_sub_pi_div_two]
  have h2 : (e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) + f * t) * d = f * (c + d * t) := by linear_combination (norm := (field_simp; ring)) h1
  rw [e1, ← show G' * (e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) + f * t) = Complex.cos (e + -((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) + f * t) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

theorem rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.conditions rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.body rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts]; try tauto,
    (((HasNonzeroDerivativeNear.var t).const_mul (show env "f" * env "fz" ≠ 0 from (mul_ne_zero (by tauto) (by tauto)))).const_add (env "c" * env "f" * env "fz" * (env "d")⁻¹)).congr fun v => by slope_values [rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts]; try ring⟩

theorem rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.heads rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.body rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have ci := Section08_05.coshIntegral_derivativeLaws_complex (fun h hh => hE h (by simp [rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.heads] at hh ⊢; simp [hh]))
  have eI := imaginaryUnit_complex (l := rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.heads) (by simp [rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts.heads]) hE
  simp [rubi04_01_10Rule006SinOverLinearClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ci.head, ci.dom, K.pow_neg_one, K.pow_two, eI] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "fz" = fz at *
  obtain ⟨⟨-, h1⟩, f0, z0, d0⟩ := hcs
  have hz := hC.2.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.2.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => c * f * fz * d⁻¹ + f * fz * x) _ t := ((hasDerivAt_id' t).const_mul (f * fz)).const_add (c * f * fz * d⁻¹)
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => c * f * fz * d⁻¹ + f * fz * x) t) from hG) hA
  refine ⟨⟨⟨hC.1, hC.2⟩, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have eJ : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := eI.1
  rw [eJ] at h1 ⊢
  have e1 : (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * (fz * Complex.I) * t) = Complex.cosh (c * f * fz * d⁻¹ + f * fz * t) := by
    show Complex.sin (e + f * (fz * Complex.I) * t) = Complex.cosh (c * f * fz * d⁻¹ + f * fz * t)
    have h3 : d * (e + -((Real.pi : ℂ) * 2⁻¹)) + -(c * f * fz * Complex.I) = 0 := h1
    rw [show e + f * (fz * Complex.I) * t = ((c * f * fz * d⁻¹ + f * fz * t) * Complex.I) + Real.pi / 2 by linear_combination (norm := (field_simp; ring)) d⁻¹ * h3,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I]
  have h2 : (c * f * fz * d⁻¹ + f * fz * t) * d = (f * fz) * (c + d * t) := by linear_combination (norm := (field_simp; ring)) 0
  rw [e1, ← show G' * (c * f * fz * d⁻¹ + f * fz * t) = Complex.cosh (c * f * fz * d⁻¹ + f * fz * t) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

theorem rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.conditions rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.body rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts]; try tauto,
    (((HasNonzeroDerivativeNear.var t).const_mul (show -(env "f" * env "fz") ≠ 0 from neg_ne_zero.2 (mul_ne_zero (by tauto) (by tauto)))).const_add (-1 * env "c" * env "f" * env "fz" * (env "d")⁻¹)).congr fun v => by slope_values [rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts]; try ring⟩

theorem rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.heads rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.heads, Heads.cosIntegral, Heads.coshIntegral, Heads.imaginaryUnit], fun E hE => ⟨rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.body rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have ci := Section08_05.coshIntegral_derivativeLaws_complex (fun h hh => hE h (by simp [rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.heads] at hh ⊢; simp [hh]))
  have eI := imaginaryUnit_complex (l := rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.heads) (by simp [rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts.heads]) hE
  simp [rubi04_01_10Rule005SinOverLinearClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, ci.head, ci.dom, K.pow_neg_one, K.pow_two, eI] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "fz" = fz at *
  obtain ⟨⟨-, h1⟩, f0, z0, d0⟩ := hcs
  have hz := hC.2.self_of_nhds
  have w0 : c + d * t ≠ 0 := hF.2.self_of_nhds.elim id (fun h => K.ne_zero _ _ h)
  obtain ⟨G', hG, hg⟩ := ci.deriv _ hz
  have hA : HasDerivAt (fun x => -(c * f * fz * d⁻¹) + -(f * fz * x)) _ t := ((hasDerivAt_id' t).const_mul (f * fz)).neg.const_add (-(c * f * fz * d⁻¹))
  have hC' := HasDerivAt.comp t (show HasDerivAt _ G' ((fun x => -(c * f * fz * d⁻¹) + -(f * fz * x)) t) from hG) hA
  refine ⟨⟨⟨hC.1, hC.2⟩, .inl d0⟩, (hC'.mul_const d⁻¹).congr_deriv ?_⟩
  have eJ : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := eI.1
  rw [eJ] at h1 ⊢
  have e1 : (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * (fz * Complex.I) * t) = Complex.cosh (-(c * f * fz * d⁻¹) + -(f * fz * t)) := by
    show Complex.sin (e + f * (fz * Complex.I) * t) = Complex.cosh (-(c * f * fz * d⁻¹) + -(f * fz * t))
    have h3 : d * (e + -((Real.pi : ℂ) * 2⁻¹)) + -(c * f * fz * Complex.I) = 0 := h1
    rw [show e + f * (fz * Complex.I) * t = -((-(c * f * fz * d⁻¹) + -(f * fz * t)) * Complex.I) + Real.pi / 2 by linear_combination (norm := (field_simp; ring)) d⁻¹ * h3,
      Complex.sin_add_pi_div_two, Complex.cos_neg, Complex.cos_mul_I]
  have h2 : (-(c * f * fz * d⁻¹) + -(f * fz * t)) * d = -(f * fz) * (c + d * t) := by linear_combination (norm := (field_simp; ring)) 0
  rw [e1, ← show G' * (-(c * f * fz * d⁻¹) + -(f * fz * t)) = Complex.cosh (-(c * f * fz * d⁻¹) + -(f * fz * t)) from hg]
  linear_combination (norm := (field_simp; ring)) (-G' / (d * (c + d * t))) * h2

end OSR.Rubi
