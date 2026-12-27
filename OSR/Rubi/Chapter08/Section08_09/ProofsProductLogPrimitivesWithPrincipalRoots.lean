module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_09.ProofsRules001To027ByReduction

@[expose] public section

/-! # The ProductLog and error-function primitives with principal constant roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem principal_root_pi_mul (E : HeadInterpretation ℂ) (u : ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    I.root (I.pi * u) 2 = I.root I.pi 2 * I.root u 2 :=
  Complex.mul_cpow (by
    change (Real.pi : ℂ).arg + u.arg ∈ _
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, zero_add]
    exact Complex.arg_mem_Ioc u) _

theorem rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_complex :
    rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.HoldsForAllExponentsWithHeads rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads .complex := by
  refine ⟨rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_complex, fun E hE => ⟨by simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm], by simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm], ?_⟩⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let K := PowerDerivativeLaws.complexWithHeads E
  let wc := Section08_09.ProductLogarithmDerivativeLaws.complex
    (fun g hg => hE g (by simp_all [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
  let rc := SquareRootLaws.complex E
  let ec := ErfDerivativeLaws.complex E
  have h := hE Heads.erfi (by simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at h

  have hv : ∀ z, I.ext.head ⟨"rubi1", "Erfi"⟩ [z] = _ := fun z => (h [z]).1
  have hd : ∀ z, I.ext.headDefined ⟨"rubi1", "Erfi"⟩ [z] := fun z => (h [z]).2.2 trivial
  dsimp only [I] at hv hd
  intro env hcs t hF
  simp [rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one, (hv _), (hd _), undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hb, hcs⟩ := hcs
  obtain ⟨⟨⟨hD, hR⟩, -⟩, hQ⟩ := hF
  have hps : I.root (I.pi * c) 2 = I.root I.pi 2 * I.root c 2 := principal_root_pi_mul E c
  have hc2 : I.root c 2 ^ 2 = c := by
    change ComplexFunctions.sqrt c ^ 2 = c
    simp [ComplexFunctions.sqrt]
  have hrd : I.root (c * Heads.complexProductLog (a + b * t)) 2 * (d + d * Heads.complexProductLog (a + b * t)) ≠ 0 :=
    hQ.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hr := left_ne_zero_of_mul hrd
  have hd : d ≠ 0 := fun h => right_ne_zero_of_mul hrd (by rw [h]; ring)
  have hr2 := rc.sq _ hR.self_of_nhds
  have hcW : c * Heads.complexProductLog (a + b * t) ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hr
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hW
  have hexp := wc.mul_exp _ hD.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hw := hasDerivAt_fun_comp (f := fun v => a + b * v) (wc.deriv _ hD.self_of_nhds hW) hf
  have hu := (hasDerivAt_fun_comp (F := fun u => I.root u 2) (f := fun v => c * Heads.complexProductLog (a + b * v))
    (rc.deriv _ hR.self_of_nhds hcW) (hw.const_mul c)).mul_const (I.root (c) 2)⁻¹
  have H := ((hasDerivAt_fun_comp (f := fun v => I.root (c * Heads.complexProductLog (a + b * v)) 2 * (I.root (c) 2)⁻¹)
    (ec.erfi_deriv _) hu).const_mul (I.root I.pi 2 * I.root (c) 2)).mul_const (b * c * d)⁻¹
  dsimp only [I] at hps
  rw [hps]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  have harg : (I.root (c * Heads.complexProductLog (a + b * t)) 2 * (I.root (c) 2)⁻¹) ^ 2 = Heads.complexProductLog (a + b * t) := by
    rw [mul_pow, hr2, inv_pow, hc2]
    field_simp
  rw [harg]
  generalize I.exp (Heads.complexProductLog (a + b * t)) = e at *
  generalize I.root (c * Heads.complexProductLog (a + b * t)) 2 = r at *
  generalize I.root (c) 2 = s at *
  have hq := rc.pi_ne
  generalize I.root I.pi 2 = q at *
  generalize Heads.complexProductLog (a + b * t) = w at *
  have hA : a + b * t = w * e := hexp.symm
  rw [hA] at hz ⊢
  have he := right_ne_zero_of_mul hz
  field_simp

theorem rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_complex :
    rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.HoldsForAllExponentsWithHeads rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads .complex := by
  refine ⟨rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_allHeadsHaveMeaning_complex, fun E hE => ⟨by simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm], by simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm], ?_⟩⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let K := PowerDerivativeLaws.complexWithHeads E
  let wc := Section08_09.ProductLogarithmDerivativeLaws.complex
    (fun g hg => hE g (by simp_all [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
  let rc := SquareRootLaws.complex E
  let ec := ErfDerivativeLaws.complex E
  have h := hE Heads.erf (by simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erf] at h

  have hv : ∀ z, I.ext.head ⟨"rubi1", "Erf"⟩ [z] = _ := fun z => (h [z]).1
  have hd : ∀ z, I.ext.headDefined ⟨"rubi1", "Erf"⟩ [z] := fun z => (h [z]).2.2 trivial
  dsimp only [I] at hv hd
  intro env hcs t hF
  simp [rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one, (hv _), (hd _), undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hb, hcs⟩ := hcs
  obtain ⟨⟨⟨hD, hR⟩, -⟩, hQ⟩ := hF
  have hps : I.root (I.pi * -c) 2 = I.root I.pi 2 * I.root (-c) 2 := principal_root_pi_mul E (-c)
  rw [mul_neg] at hps
  have hc2 : I.root (-c) 2 ^ 2 = (-c) := by
    change ComplexFunctions.sqrt (-c) ^ 2 = (-c)
    simp [ComplexFunctions.sqrt]
  have hrd : I.root (c * Heads.complexProductLog (a + b * t)) 2 * (d + d * Heads.complexProductLog (a + b * t)) ≠ 0 :=
    hQ.self_of_nhds.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hr := left_ne_zero_of_mul hrd
  have hd : d ≠ 0 := fun h => right_ne_zero_of_mul hrd (by rw [h]; ring)
  have hr2 := rc.sq _ hR.self_of_nhds
  have hcW : c * Heads.complexProductLog (a + b * t) ≠ 0 := by rw [← hr2]; exact pow_ne_zero 2 hr
  have hc := left_ne_zero_of_mul hcW
  have hW := right_ne_zero_of_mul hcW
  have hw1 := wc.one_add_ne _ hD.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hW
  have hexp := wc.mul_exp _ hD.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hw := hasDerivAt_fun_comp (f := fun v => a + b * v) (wc.deriv _ hD.self_of_nhds hW) hf
  have hu := (hasDerivAt_fun_comp (F := fun u => I.root u 2) (f := fun v => c * Heads.complexProductLog (a + b * v))
    (rc.deriv _ hR.self_of_nhds hcW) (hw.const_mul c)).mul_const (I.root (-c) 2)⁻¹
  have H := ((hasDerivAt_fun_comp (f := fun v => I.root (c * Heads.complexProductLog (a + b * v)) 2 * (I.root (-c) 2)⁻¹)
    (ec.erf_deriv _) hu).const_mul (I.root I.pi 2 * I.root (-c) 2)).mul_const (b * c * d)⁻¹
  dsimp only [I] at hps
  rw [hps]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; simp only [mul_inv]; ring)
  have harg : -(I.root (c * Heads.complexProductLog (a + b * t)) 2 * (I.root (-c) 2)⁻¹) ^ 2 = Heads.complexProductLog (a + b * t) := by
    rw [mul_pow, hr2, inv_pow, hc2]
    field_simp
  rw [harg]
  generalize I.exp (Heads.complexProductLog (a + b * t)) = e at *
  generalize I.root (c * Heads.complexProductLog (a + b * t)) 2 = r at *
  generalize I.root (-c) 2 = s at *
  have hq := rc.pi_ne
  generalize I.root I.pi 2 = q at *
  generalize Heads.complexProductLog (a + b * t) = w at *
  have hA : a + b * t = w * e := hexp.symm
  rw [hA] at hz ⊢
  have he := right_ne_zero_of_mul hz
  field_simp
end OSR.Rubi
