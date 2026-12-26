module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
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
  offCutReal := [(.app2 .mul (.fn "k" (.args [(.var "d"), (.var "e")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "d"), (.var "e")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  description := "Logarithmic partial fraction reduction off the cut, with nonzero coefficient denominator" }

def rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = e = 1`, `k(d,e) = 1`, at `x = 1`. -/
theorem rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts .complex := by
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

/-- Instance: `a = b = c = d = e = 1`, `k(d,e) = 1`, at `x = 1`. -/
theorem rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReductionAwayFromBranchCuts, rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction]
  let I := FieldInterpretation.real.withHeadInterpretation E
  have L := InterpretationLaws.realWithHeads E
  refine ⟨?_, L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_⟩
  · intro env hc _
    have hc := L.allConditionsHold_of_conditions hc
    simp only [List.cons_append, List.nil_append] at hc
    read_rule at hc
    casesm* _ ∧ _
    let k := I.ext.fn "k" [env "d", env "e"]
    have hk : k ≠ 0 := by assumption
    have hv : env "e" ≠ 0 := by assumption
    have hq : env "c" ≠ 0 := by assumption
    let y : ℝ := (k⁻¹ - env "d") * (env "e")⁻¹
    have e : k * (env "d" + env "e" * y) = 1 := by
      dsimp [y]
      field_simp
      ring
    have hpos : ∀ᶠ x in 𝓝 y, 0 < k * (env "d" + env "e" * x) := by
      refine ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_mem
        (isOpen_Ioi.mem_nhds ?_))
      change 0 < k * (env "d" + env "e" * y)
      rw [e]; norm_num
    have hn := eventually_ne_zero_quadratic (env "a") (env "b") hq y
    obtain ⟨z, hz, hp⟩ := (hn.and (hpos.filter_mono nhdsWithin_le_nhds)).exists
    have hC : ContinuousAt (fun x : ℝ => env "a" + env "b" * x + env "c" * x ^ 2) z := by fun_prop
    have hz' := hC.eventually_ne hz
    have hP : ContinuousAt (fun x : ℝ => k * (env "d" + env "e" * x)) z := by fun_prop
    have hp' := hP.eventually_mem (isOpen_Ioi.mem_nhds hp)
    refine ⟨z, ?_⟩
    filter_upwards [hz', hp'] with x hx hxp
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩
    · read_rule
      refine ⟨.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, .inr ?_⟩
      apply L.pow.defined_neg_one
      rw [L.pow.pow_two]
      refine mul_ne_zero (right_ne_zero_of_mul hxp.ne') ?_
      simpa only [add_assoc] using hx
    · intro z hz
      obtain rfl := List.mem_singleton.1 hz
      read_rule
      exact ⟨by assumption, hxp⟩
  have key := (definedWithPowers_undefinedOnBranchCutsOf_real
    rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction.body [(.app2 .mul (.fn "k" (.args [(.var "d"), (.var "e")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]).1
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  have ht := And.intro ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 key.1) (key.2 _ List.mem_cons_self).2
  simp only [rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction] at ht
  simp only [List.cons_append, List.nil_append, undefinedOnBranchCutsOf] at hc ⊢
  read_rule at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ht ⊢
  have hK : I.ext.fnDefined "k" [d, e] := by casesm* _ ∧ _; assumption
  generalize I.ext.fn "k" [d, e] = k at hc ht ⊢
  casesm* _ ∧ _
  have hq : (a + b * t + c * t ^ 2) ≠ 0 := by
    have hprod : (d + e * t) * (a + b * t + c * t ^ 2) ≠ 0 := by assumption
    exact right_ne_zero_of_mul hprod
  have hk : k ≠ 0 := by assumption
  have hcut : 0 < k * (d + e * t) := by assumption
  have hlin : d + e * t ≠ 0 := right_ne_zero_of_mul (hcut.ne')
  have hS : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by assumption
  generalize eS : (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = S at hS ⊢
  have H : HasDerivAt (fun x => k * (d + e * x)) (k * e) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul e).const_add d).const_mul k
  have hlog := ((Real.hasDerivAt_log hcut.ne').comp t H).const_mul e |>.mul_const S⁻¹
  refine ⟨_, hlog, hasDerivAt_const t (1 * S⁻¹), ?_, ?_⟩
  · refine ⟨⟨⟨hK, hcut⟩, hS⟩, hS, hq⟩
  · simp only [mul_inv, zero_mul, add_zero, one_mul]
    generalize eQ : a + b * t + c * t ^ 2 = Q at hq ⊢
    generalize eL : d + e * t = V at hlin ⊢
    field_simp
    rw [← eQ, ← eL, ← eS]
    ring

end OSR.Rubi
