module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules027To047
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
def rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts : CalculusRule := { rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts"
  conditions := rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  description := "Logarithmic partial fraction reduction off the cut, with nonzero coefficient denominator" }

def rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = 1`, `k(c,d) = 1`, at `x = 1`. -/
theorem rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts.heads rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAwayFromBranchCuts, rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction]
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_⟩
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ _ z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    simp only [List.cons_append, List.nil_append] at hc
    read_rule at hc ⊢
    casesm* _ ∧ _
    have h₁ : env "d" ≠ 0 := by assumption
    have h₂ : I.ext.fn "k" [env "c", env "d"] ≠ 0 := by assumption
    exact ⟨.of_forall fun _ => by assumption, (((HasNonzeroDerivativeNear.var t).const_mul h₁).const_add _).const_mul h₂⟩
  have ht := termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction.body
    (.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (Function.update env "x" t)
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  simp only [List.cons_append, List.nil_append, undefinedOnBranchCutsOf] at hc ⊢
  simp only [rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction] at ht
  read_rule at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ht ⊢
  have hK : I.ext.fnDefined "k" [c, d] := by casesm* _ ∧ _; assumption
  generalize I.ext.fn "k" [c, d] = k at hc ht ⊢
  casesm* _ ∧ _
  have hq : (a + b * t ^ 2) ≠ 0 := by
    have hprod : (c + d * t) * (a + b * t ^ 2) ≠ 0 := by assumption
    exact right_ne_zero_of_mul hprod
  have hk : k ≠ 0 := by assumption
  have hcut : k * (c + d * t) ∈ Complex.slitPlane := by assumption
  have hlin : c + d * t ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hcut)
  have hS : (b * c ^ 2 + a * d ^ 2) ≠ 0 := by assumption
  generalize eS : (b * c ^ 2 + a * d ^ 2) = S at hS ⊢
  have H : HasDerivAt (fun x => k * (c + d * x)) (k * d) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul d).const_add c).const_mul k
  have hlog := ((Complex.hasDerivAt_log hcut).comp t H).const_mul d |>.mul_const S⁻¹
  refine ⟨_, hlog, hasDerivAt_const t (b * S⁻¹), ?_, ?_⟩
  · refine ⟨⟨⟨hK, Complex.slitPlane_ne_zero hcut⟩, hS⟩, hS, hq⟩
  · simp only [mul_inv, zero_mul, add_zero, one_mul]
    generalize eQ : a + b * t ^ 2 = Q at hq ⊢
    generalize eL : c + d * t = V at hlin ⊢
    field_simp
    rw [← eQ, ← eL, ← eS]
    ring

/-- With the nonzero coefficient denominator, use the real logarithm of an absolute value. -/
def rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm : CalculusRule := { rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm"
  conditions := rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  description := "Logarithmic partial fraction reduction with a real logarithm of an absolute value" }

def rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = 1`, `k(c,d) = -1`, at `x = 1`. -/
theorem rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm.heads rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReductionAbsoluteValueForm, rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction]
  let I := FieldInterpretation.real.withHeadInterpretation E
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t ht => ?_
  simp only [List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ht ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ht ⊢
  have hK : I.ext.fnDefined "k" [c, d] := by casesm* _ ∧ _; assumption
  generalize I.ext.fn "k" [c, d] = k at hc ht ⊢
  casesm* _ ∧ _
  have hprod : (c + d * t) * (a + b * t ^ 2) ≠ 0 := by assumption
  have hq := right_ne_zero_of_mul hprod
  have hk : k ≠ 0 := by assumption
  have hlin := left_ne_zero_of_mul hprod
  have hlogArg := mul_ne_zero hk hlin
  have hS : (b * c ^ 2 + a * d ^ 2) ≠ 0 := by assumption
  generalize eS : (b * c ^ 2 + a * d ^ 2) = S at hS ⊢
  have H : HasDerivAt (fun x => k * (c + d * x)) (k * d) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul d).const_add c).const_mul k
  have hlog := ((Real.hasDerivAt_log hlogArg).comp t H).const_mul d |>.mul_const S⁻¹
  refine ⟨_, hlog, hasDerivAt_const t (b * S⁻¹), ?_, ?_⟩
  · refine ⟨⟨⟨⟨hK, trivial⟩, hlogArg⟩, hS⟩, hS, hq⟩
  · simp only [mul_inv, zero_mul, add_zero, one_mul]
    generalize eQ : a + b * t ^ 2 = Q at hq ⊢
    generalize eL : c + d * t = V at hlin ⊢
    field_simp
    rw [← eQ, ← eL, ← eS]
    ring

end OSR.Rubi
