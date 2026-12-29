module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules021To081
import OSR.Rubi.Chapter07.Section07_03_06.ProofsRealArctanhDefinedSplit
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealPowers

@[expose] public section

/-! # Split orders of the normalized exterior arccoth base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The exterior real chart makes the normalized base positive. -/
def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit : CalculusRule := { rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting with
  id := "integration.rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:75"
  offCutComplex := []
  conditions := [.eq (.fn "k" (.args [.var "p"])) (.fn "k" (.args [.var "p"])),
    .or (.int (.fn "k" (.args [.var "p"]))) (.gt (.var "c") (.int 0)),
    .eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)] }

def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit.heads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingWithDefinedSplit] at hc hF ⊢
  slope_values [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting] at hc hF ⊢
  obtain ⟨hK, hSplit, hbalance⟩ := hc
  let k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]
  have hk : (∃ j : ℤ, k = j) ∨ 0 < env "c" := hSplit.imp And.right id
  have hU : P.powDefined (env "c" + env "d" * (x^2)⁻¹) (env "p") := hF.1.2.2
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul hF.2.1
  have x0 : x ≠ 0 := right_ne_zero_of_mul hF.2.1
  obtain ⟨hlo, hhi⟩ := (real_arctanh_defined_iff _).1 hF.2.2
  have hsum : 0 < 1 + -1 * (env "a"^2 * x^2)⁻¹ := by
    have he : (env "a"^2 * x^2)⁻¹ = ((env "a" * x)⁻¹)^2 := by rw [← mul_pow, inv_pow]
    rw [he]
    nlinarith [mul_pos (show 0 < 1 + (env "a" * x)⁻¹ by linarith)
      (show 0 < 1 - (env "a" * x)⁻¹ by linarith)]
  have he : env "c" + env "d" * (x^2)⁻¹ = env "c" * (1 + -1 * (env "a"^2 * x^2)⁻¹) := by
    field_simp
    linear_combination hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [he, h, zero_mul])
  obtain ⟨hC, hU', H⟩ := real_normalized_defined_split (E := E) he hsum hU hk
  have hV : P.powDefined (1 + -1 * (env "a"^2 * x^2)⁻¹) (env "p") := .inl hsum
  have hV' : P.powDefined (1 + -1 * (env "a"^2 * x^2)⁻¹) (env "p" + -1*k) := .inl hsum
  dsimp [k] at hC hU' hV' H
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd : -2 * env "d" * x * (x ^ 2) ^ (-2 : ℤ) =
        env "c" * (2 * env "a"^2 * x * (env "a"^2 * x^2)^(-2 : ℤ)) := by
      rw [zpow_neg, zpow_neg]
      field_simp
      linear_combination -hbalance
    have D := logarithmic_derivative_eq_of_proportional u0 hsum.ne' he hd
    linear_combination (env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) * D
  · simp only [realWithHeads_pow]
    linear_combination ((I.ext.fn "u" [x]) * I.exp (env "n" * I.fn .arctanh (env "a" * x)⁻¹)) * H

end OSR.Rubi
