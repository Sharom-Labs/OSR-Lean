module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_quadratic_partial_fraction {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {a b c d t : 𝕜} {log I₁ I₂ : 𝕜 → 𝕜}
    (ha : a ≠ 0) (ht : t ≠ 0) (hQ : a + b * t ^ 2 ≠ 0)
    (hl : HasDerivAt log t⁻¹ t)
    (h₁ : HasDerivAt I₁ (a + b * t ^ 2)⁻¹ t)
    (h₂ : HasDerivAt I₂ (t * (a + b * t ^ 2)⁻¹) t) :
    HasDerivAt (fun v => c ^ 2 * a⁻¹ * log v + 2 * c * d * I₁ v - (b * c ^ 2 - a * d ^ 2) * a⁻¹ * I₂ v)
      ((c + d * t) ^ 2 * (t * (a + b * t ^ 2))⁻¹) t := by
  apply (((hl.const_mul (c ^ 2 * a⁻¹)).fun_add (h₁.const_mul (2 * c * d))).fun_sub
    (h₂.const_mul ((b * c ^ 2 - a * d ^ 2) * a⁻¹))).congr_deriv
  generalize h : a + b * t ^ 2 = Q at hQ ⊢
  field_simp
  rw [← h]
  ring

/-- The real logarithm of the absolute value covers both sides of zero. -/
def rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm : CalculusRule := { rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction with
  id := rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction.id ++ "AbsoluteValueForm"
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "a") (.int (-1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 2)))) (.pow (.var "a") (.int (-1)))) (.var "I2")))) }

def rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.heads : List HeadSemantics := []

/-- Keep the complex result and remove only the principal logarithm's cut. -/
def rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts : CalculusRule := { rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction with
  id := rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction.id ++ "AwayFromBranchCuts"
  offCutComplex := [.var "x"] }

def rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = 1`, at `x = -1`. -/
theorem rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.heads rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.heads], fun E _ => ?_⟩
  change ReductionHoldsForAllExponents _ _ "x" rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.conditions
    rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.body rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.result rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm.integrals
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  simp [rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAbsoluteValueForm, rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, K.pow_two] at hc hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  have ha : a ≠ 0 := by tauto
  have hprod : ∀ᶠ v in 𝓝 t, v * (a + b * v ^ 2) ≠ 0 := hF.mono fun v hv =>
    hv.elim (fun h => mul_ne_zero h.1 h.2) fun hd => L.pow.ne_zero _ _ hd
  have ht := hprod.mono fun _ hv => left_ne_zero_of_mul hv
  have hQ := hprod.mono fun _ hv => right_ne_zero_of_mul hv
  refine ⟨hQ.mono (fun _ hv => .inl hv), fun Φ h₁ h₂ => ?_⟩
  simp [assignmentWithIntegralValues, ln_defined_abs_real, ln_abs_real, abs_defined_real]
  refine ⟨⟨⟨.inl ha, ht⟩, .inl ha⟩, ?_⟩
  simpa only [a, b, c, d, mul_inv, mul_comm t⁻¹, neg_mul, one_mul, ← sub_eq_add_neg] using
    hasDerivAt_quadratic_partial_fraction (c := c) (d := d) ha ht.self_of_nhds hQ.self_of_nhds (Real.hasDerivAt_log ht.self_of_nhds) h₁ h₂


/-- Instance: `a = b = c = d = 1`, at `x = 1`. -/
theorem rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.heads rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun _ => trivial, (HasNonzeroDerivativeNear.var t).congr fun v => by simp [exprValue]⟩
  change ReductionHoldsForAllExponents _ _ "x" rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.conditions
    (undefinedOnBranchCutsOf rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.body rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.offCutComplex)
    rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.result rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts.integrals
  intro env hc t hcut
  have hF := hcut.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hcut.mono fun v hv => by
    simpa [evalWithPowers, rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts] using
      (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2 (.var "x") (by simp [rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts])).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hcut
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReductionAwayFromBranchCuts, rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, K.pow_two] at hc hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  have ha : a ≠ 0 := by tauto
  have hprod : ∀ᶠ v in 𝓝 t, v * (a + b * v ^ 2) ≠ 0 := hF.mono fun v hv =>
    hv.elim (fun h => mul_ne_zero h.1 h.2) fun hd => L.pow.ne_zero _ _ hd
  have ht := hprod.mono fun _ hv => left_ne_zero_of_mul hv
  have hQ := hprod.mono fun _ hv => right_ne_zero_of_mul hv
  refine ⟨hQ.mono (fun _ hv => .inl hv), fun Φ h₁ h₂ => ?_⟩
  simp [assignmentWithIntegralValues, show ∀ w, (FieldInterpretation.complex.withHeadInterpretation E).ln w = Complex.log w from fun _ => rfl]
  refine ⟨⟨⟨.inl ha, ht⟩, .inl ha⟩, ?_⟩
  simpa only [a, b, c, d, mul_inv, mul_comm t⁻¹, neg_mul, one_mul, ← sub_eq_add_neg] using
    hasDerivAt_quadratic_partial_fraction (c := c) (d := d) ha ht.self_of_nhds hQ.self_of_nhds (Complex.hasDerivAt_log hC.self_of_nhds) h₁ h₂


end OSR.Rubi
