module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Partial fraction reduction away from the logarithm cut, with nonzero partial fraction denominator. -/
def rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction with
  id := "integration.rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts"
  conditions := rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "d"), (.var "e")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  description := "Logarithmic partial fraction reduction off the cut, with nonzero coefficient denominator" }

def rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = e = 1`, `k(d,e) = 1`, at `x = 1`. -/
theorem rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction]
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_⟩
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ _ z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    simp only [List.cons_append, List.nil_append] at hc
    read_rule at hc ⊢
    casesm* _ ∧ _
    have h₁ : env "e" ≠ 0 := by assumption
    have h₂ : I.ext.fn "k" [env "d", env "e"] ≠ 0 := by assumption
    exact ⟨.of_forall fun _ => by assumption, (((HasNonzeroDerivativeNear.var t).const_mul h₁).const_add _).const_mul h₂⟩
  have ht := termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction.body
    (.app2 .mul (.fn "k" (.args [(.var "d"), (.var "e")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (Function.update env "x" t)
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  simp only [List.cons_append, List.nil_append, undefinedOnBranchCutsOf] at hc ⊢
  simp only [rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction] at ht
  read_rule at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ht ⊢
  have hK : I.ext.fnDefined "k" [d, e] := by casesm* _ ∧ _; assumption
  generalize I.ext.fn "k" [d, e] = k at hc ht ⊢
  casesm* _ ∧ _
  have hq : (a + b * t + c * t ^ 2) ≠ 0 := by
    have hprod : (d + e * t) * (a + b * t + c * t ^ 2) ≠ 0 := by assumption
    exact right_ne_zero_of_mul hprod
  have hk : k ≠ 0 := by assumption
  have hcut : k * (d + e * t) ∈ Complex.slitPlane := by assumption
  have hlin : d + e * t ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hcut)
  have hS : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by assumption
  generalize eS : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = S at hS ⊢
  have H : HasDerivAt (fun x => k * (d + e * x)) (k * e) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul e).const_add d).const_mul k
  have hlog := ((Complex.hasDerivAt_log hcut).comp t H).const_mul e |>.mul_const S⁻¹
  refine ⟨_, hlog, hasDerivAt_const t (1 * S⁻¹), ?_, ?_⟩
  · refine ⟨⟨⟨hK, Complex.slitPlane_ne_zero hcut⟩, hS⟩, hS, hq⟩
  · simp only [mul_inv, zero_mul, add_zero, one_mul]
    generalize eQ : a + b * t + c * t ^ 2 = Q at hq ⊢
    generalize eL : d + e * t = V at hlin ⊢
    field_simp
    rw [← eQ, ← eL, ← eS]
    ring

/-- With the nonzero coefficient denominator, use the real logarithm of an absolute value. -/
def rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm : CalculusRule := { rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction with
  id := "integration.rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm"
  conditions := rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "d"), (.var "e")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")))
  description := "Logarithmic partial fraction reduction with a real logarithm of an absolute value" }

def rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = e = 1`, `k(d,e) = -1`, at `x = 1`. -/
theorem rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm.heads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAbsoluteValueForm, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction]
  let I := FieldInterpretation.real.withHeadInterpretation E
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t ht => ?_
  simp only [List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ht ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ht ⊢
  have hK : I.ext.fnDefined "k" [d, e] := by casesm* _ ∧ _; assumption
  generalize I.ext.fn "k" [d, e] = k at hc ht ⊢
  casesm* _ ∧ _
  have hprod : (d + e * t) * (a + b * t + c * t ^ 2) ≠ 0 := by assumption
  have hq := right_ne_zero_of_mul hprod
  have hk : k ≠ 0 := by assumption
  have hlin := left_ne_zero_of_mul hprod
  have hlogArg := mul_ne_zero hk hlin
  have hS : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by assumption
  generalize eS : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = S at hS ⊢
  have H : HasDerivAt (fun x => k * (d + e * x)) (k * e) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul e).const_add d).const_mul k
  have hlog := ((Real.hasDerivAt_log hlogArg).comp t H).const_mul e |>.mul_const S⁻¹
  refine ⟨_, hlog, hasDerivAt_const t (1 * S⁻¹), ?_, ?_⟩
  · refine ⟨⟨⟨⟨hK, trivial⟩, hlogArg⟩, hS⟩, hS, hq⟩
  · simp only [mul_inv, zero_mul, add_zero, one_mul]
    generalize eQ : a + b * t + c * t ^ 2 = Q at hq ⊢
    generalize eL : d + e * t = V at hlin ⊢
    field_simp
    rw [← eQ, ← eL, ← eS]
    ring

end OSR.Rubi
