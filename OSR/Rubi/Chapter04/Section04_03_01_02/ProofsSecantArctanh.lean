module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts : CalculusRule := { rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm with
  id := "integration.rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))] }

def rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.conditions rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.body rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  change AllConditionsHold _ _ env rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm.conditions at hc
  slope_values [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm] at hc
  have hf : env "f" ≠ 0 := hc.2.2.2
  have hv := hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (hf)
  simp only [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by slope_values [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts], (hv.const_add 1).congr fun v => by slope_values [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts]⟩
  · exact ⟨.of_forall fun v => by slope_values [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts], ((hv.const_mul (show (-1 : ℂ) ≠ 0 by norm_num)).const_add 1).congr fun v => by slope_values [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts]⟩

/-- Instance: `a = b = f = 1` and `e = x = 0`. -/
theorem rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.heads rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.body rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.offCutComplex) rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedFormAwayFromBranchCuts, rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm,
    DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, L.fn.sec_eq, L.fn.tan_eq] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have hc : I.cos (e + f * t) ≠ 0 := hF.1.self_of_nhds
  have hf : f ≠ 0 := hcs.2.2.2
  have hA : ∀ z : ℂ, 1 + z ∈ Complex.slitPlane → 1 + -z ∈ Complex.slitPlane → I.fnDefined .arctanh z :=
    fun z h1 h2 => ⟨h1, by rwa [sub_eq_add_neg]⟩
  have hl : HasDerivAt (fun v : ℂ => e + f * v) f t := (((hasDerivAt_id' t).const_mul f).const_add e).congr_deriv (mul_one f)
  have hs := (L.fn.sin (e + f * t)).comp t hl
  have hcos := (L.fn.cos (e + f * t)).comp t hl
  have ht := (HasDerivAt.comp t (h := fun v => I.sin (e + f * v))
    (ic.hasDerivAt_arctanh _ (hA _ hC.1.self_of_nhds hC.2.self_of_nhds)) hs).const_mul (b ^ 2)
  refine ⟨?_, ?_⟩
  · exact ⟨(hC.1.and hC.2).mono fun v hv => hA _ hv.1 hv.2, .inl hf⟩
  · refine (((ht.mul_const f⁻¹).add ((hcos.const_mul (-2 * a * b)).mul_const f⁻¹)).add
      ((hs.const_mul (a ^ 2 + -(b ^ 2))).mul_const f⁻¹)).congr_of_eventuallyEq (.of_forall fun v => ?_) |>.congr_deriv ?_
    · simp only [Pi.add_apply, Function.comp_apply]
      ring
    · have hsq := L.fn.sq (e + f * t)
      have he : 1 + -I.sin (e + f * t) ^ 2 = I.cos (e + f * t) ^ 2 := by linear_combination -hsq
      rw [he]
      change b ^ 2 * ((I.cos (e + f * t) ^ 2)⁻¹ * (I.cos (e + f * t) * f)) * f⁻¹ +
        (-2 * a * b * (-I.sin (e + f * t) * f) * f⁻¹) +
        (a ^ 2 + -(b ^ 2)) * (I.cos (e + f * t) * f) * f⁻¹ =
        (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) ^ 2 * I.cos (e + f * t)
      change I.sin (e + f * t) ^ 2 + I.cos (e + f * t) ^ 2 = 1 at hsq
      generalize I.cos (e + f * t) = C at *
      generalize I.sin (e + f * t) = S at *
      field_simp [hc, hf]
      linear_combination -b ^ 2 * hsq

end OSR.Rubi
