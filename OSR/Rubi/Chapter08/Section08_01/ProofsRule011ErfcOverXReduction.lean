module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules001To024OfPowersOfErfErfcAndErfi
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: `Erfc[b x]/x` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(x)`, which over ℝ has a value for `x > 0` only. With `ln|x|` the formula
holds at every `x ≠ 0`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_01Rule011ErfcOverXReduction` over ℝ with `ln|x|` instead of `ln(x)`: it holds on both sides of 0. -/
def rubi08_01Rule011ErfcOverXReductionCorrected : CalculusRule := {rubi08_01Rule011ErfcOverXReduction with
  id := rubi08_01Rule011ErfcOverXReduction.id ++ "Corrected"
  result := (.app2 .add (.app1 .ln (.app1 .abs (.var "x"))) (.app2 .mul (.int (-1)) (.var "I1")))
  offCutReal := []
  offCutComplex := []}

noncomputable def rubi08_01Rule011ErfcOverXReductionCorrected.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfc]

theorem rubi08_01Rule011ErfcOverXReductionCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule011ErfcOverXReductionCorrected.heads rubi08_01Rule011ErfcOverXReductionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule011ErfcOverXReductionCorrected.heads, Heads.erf, Heads.erfc],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hG := ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule011ErfcOverXReductionCorrected.heads]) hE
  have hGc := ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule011ErfcOverXReductionCorrected.heads]) hE
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v h => by
    simp [rubi08_01Rule011ErfcOverXReductionCorrected, rubi08_01Rule011ErfcOverXReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hGc.dom,
      K.pow_neg_one] at h
    exact K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  refine ⟨?_, fun Φ hΦ => ⟨hx0.mono fun v hv => ?_, ?_⟩⟩
  · simp only [rubi08_01Rule011ErfcOverXReductionCorrected, rubi08_01Rule011ErfcOverXReduction, List.mem_singleton, forall_eq]
    exact hx0.mono fun v hv => by
      simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hG.dom, hv]
  · simp [rubi08_01Rule011ErfcOverXReductionCorrected, rubi08_01Rule011ErfcOverXReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, abs_defined_real, ln_defined_abs_real, hv]
  · have h1 := hΦ _ (List.mem_singleton.2 rfl)
    refine (((Real.hasDerivAt_log hx0.self_of_nhds).fun_add (h1.const_mul (-1))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp [rubi08_01Rule011ErfcOverXReductionCorrected, rubi08_01Rule011ErfcOverXReduction, evalWithPowers, evalArgumentsWithPowers, hG.head, hGc.head, K.pow_neg_one, Heads.realErfc]
      ring
    · simp [rubi08_01Rule011ErfcOverXReductionCorrected, rubi08_01Rule011ErfcOverXReduction, evalWithPowers, assignmentWithIntegralValues, ln_abs_real]

end

end OSR.Rubi
