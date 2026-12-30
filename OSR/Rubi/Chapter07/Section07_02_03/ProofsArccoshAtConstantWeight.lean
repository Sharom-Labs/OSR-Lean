module

public import OSR.Rubi.Chapter07.Section07_02_03.ProofsRules001To025OfPowerOfLinearInArccosh
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ArccoshConstantWeight

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def inv (z : Expr) := z.pow (.int (-1))
def rt (z : Expr) := Expr.app2 .root z (.int 2)
def cx := mul (.var "c") (.var "x")
def lin (d e : String) := add (.var d) (mul (.var e) (.var "x"))
def ratio (k : ℤ) (d e : String) := mul (rt (add (.int k) cx)) (inv (rt (lin d e)))

private theorem affine_deriv {F : Type} [NontriviallyNormedField F] (a b t : F) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using (((hasDerivAt_id' t).const_mul b).const_add a)

private theorem root_ratio_deriv {F : Type} [NontriviallyNormedField F] [CharZero F]
    {I : FieldInterpretation F} (ic : InverseFunctionDerivativeLaws I) {a b q s t : F}
    (hu : I.rootDefined (a + b*t) 2) (hv : I.rootDefined (q + s*t) 2)
    (hu0 : I.root (a + b*t) 2 ≠ 0) (hv0 : I.root (q + s*t) 2 ≠ 0)
    (hrel : b * (q+s*t) = s * (a+b*t)) :
    HasDerivAt (fun x => I.root (a+b*x) 2 * (I.root (q+s*x) 2)⁻¹) 0 t := by
  have D1 := (ic.root _ hu (ic.radicand_ne_zero_of_root_ne_zero hu hu0)).comp t (affine_deriv a b t)
  have D2 := (ic.root _ hv (ic.radicand_ne_zero_of_root_ne_zero hv hv0)).comp t (affine_deriv q s t)
  have D := D1.fun_mul (D2.fun_inv hv0)
  apply D.congr_deriv
  rw [← ic.root_sq _ hu, ← ic.root_sq _ hv] at hrel
  simp only [Function.comp_apply]
  generalize I.root (a + b * t) 2 = U at *
  generalize I.root (q + s * t) 2 = V at *
  field_simp
  linear_combination hrel

end ArccoshConstantWeight

open ArccoshConstantWeight in
def rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight : CalculusRule :=
  { rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate with
    id := "integration.rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight"
    conditions := [.eq (.var "e1") (mul (.var "c") (.var "d1")),
      .eq (.var "e2") (mul (mul (.int (-1)) (.var "c")) (.var "d2")), .eq (.var "b") (.int 0)]
    result := mul (mul (ratio 1 "d1" "e1") (ratio (-1) "d2" "e2"))
      (mul (.app1 .arccosh cx) (mul ((Expr.var "a").pow (.var "n")) (inv (.var "c")))) }

open ArccoshConstantWeight in
private theorem arccosh_constant_weight_of_laws {F : Type} [NontriviallyNormedField F] [CharZero F]
    {I : FieldInterpretation F} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight.conditions
      rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight.body
      rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight.result := by
  intro env hc t hF
  simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight,
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate,
    ArccoshConstantWeight.mul, ArccoshConstantWeight.add, ArccoshConstantWeight.inv, ArccoshConstantWeight.rt,
    ratio, lin, cx, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2,
    env "e1" = e1, env "e2" = e2, env "n" = n at *
  obtain ⟨rfl, rfl, rfl⟩ := hc
  simp only [zero_mul, add_zero, eventually_const] at hF ⊢
  obtain ⟨⟨hA, hAn⟩, ⟨hR1, hR2⟩, hR⟩ := hF
  have hc : c ≠ 0 := fun hz => chc.zero (by simpa [hz] using hA.self_of_nhds)
  have hN := chc.eventually_sqrt_factors_defined_ne_zero ic hA
  have hn : ∀ᶠ x in 𝓝 t, I.root (d1 + c*d1*x) 2 ≠ 0 ∧ I.root (d2 + -(c*d2)*x) 2 ≠ 0 :=
    hR.mono fun _ h => h.elim id (fun h => mul_ne_zero_iff.mp (K.ne_zero _ _ h))
  have h1 := root_ratio_deriv ic (hN.1.self_of_nhds.2) hR1.self_of_nhds (hN.2.self_of_nhds.2) hn.self_of_nhds.1 (by ring)
  have h2 := root_ratio_deriv ic (hN.1.self_of_nhds.1) hR2.self_of_nhds (hN.2.self_of_nhds.1) hn.self_of_nhds.2 (by ring)
  have hd := (chc.arccosh _ hA.self_of_nhds
    (ic.radicand_ne_zero_of_root_ne_zero hN.1.self_of_nhds.1 hN.2.self_of_nhds.1)).comp t
    ((hasDerivAt_id' t).const_mul c |>.congr_deriv (mul_one _))
  refine ⟨?_, (((h1.fun_mul h2).fun_mul (hd.mul_const (P.pow a n * c⁻¹))).congr_deriv ?_)⟩
  · exact ⟨⟨⟨hN.1.mono fun _ h => h.2, hR1, hn.mono fun _ h => Or.inl h.1⟩,
        hN.1.mono fun _ h => h.1, hR2, hn.mono fun _ h => Or.inl h.2⟩, hA, hAn, .inl hc⟩
  · simp only [zero_mul, mul_zero, zero_add, Function.comp_apply]
    field_simp [hn.self_of_nhds.1, hn.self_of_nhds.2, hN.2.self_of_nhds.1, hN.2.self_of_nhds.2]

theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight_holds_complex :
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| arccosh_constant_weight_of_laws PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex ArccoshDerivativeLaws.complex

/-- The release #6 / list #5 source does not test the three denominator factors. -/
def rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted : CalculusRule :=
  { rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm with
    id := "integration.rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted"
    conditions := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm.conditions.take 3 }

private def zeroWeightSample (s : String) : ℂ :=
  if s = "b" then 0 else if s = "d2" then -1 else 1

theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted_covered_by_variants_complex :
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted.CoveredByVariants []
      [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    refine ⟨E, zeroWeightSample, 2, by simp [HeadInterpretation.Admits], ?_⟩
    constructor
    · norm_num [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, zeroWeightSample]
    · have pos1 : (1 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
      have left : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -1 + v) 2 by fun_prop).eventually
          (Complex.isOpen_slitPlane.mem_nhds (by norm_num))
      have right : ∀ᶠ v in 𝓝 (2 : ℂ), 1 + v ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => 1 + v) 2 by fun_prop).eventually
          (Complex.isOpen_slitPlane.mem_nhds (by norm_num))
      filter_upwards [left, right] with v hl hr
      have hs (z : ℂ) (hz : z ∈ Complex.slitPlane) : ComplexFunctions.sqrt z ≠ 0 :=
        InverseFunctionDerivativeLaws.complex.root_ne_zero (⟨(intValue?_eq_some_iff _ _).2 (by norm_num), Or.inl hz⟩) (Complex.slitPlane_ne_zero hz)
      have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
      have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
      simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, zeroWeightSample, sub_eq_neg_add,
        hl, hr, hs _ hl, hs _ hr, i2, im]
      exact Or.inl pos1
  · intro E _ env t ⟨hc, ht⟩
    have hcond := hc
    simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, CoverageReading.complex,
      ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at hcond
    have hv := ht.self_of_nhds
    simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormAsPrinted, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, CoverageReading.complex,
      HasValueOffCuts, evalWithPowers, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv
    have hc0 : env "c" ≠ 0 := by
      intro hz
      have hh := hv.1.1
      rw [hz, zero_mul] at hh
      norm_num [Complex.mem_slitPlane_iff] at hh
    by_cases hb : env "b" = 0
    · refine ⟨rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight, by simp, ?_, ht⟩
      simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormConstantWeight, ArccoshConstantWeight.mul, CoverageReading.complex,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hcond.1, hcond.2.1, hb]
    · refine ⟨rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, by simp, ?_, ht⟩
      have hn : env "n" + 1 ≠ 0 := by
        intro he
        exact hcond.2.2 (eq_neg_of_add_eq_zero_left he)
      simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, CoverageReading.complex,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hcond.1, hcond.2.1, hcond.2.2, hb, hc0, hn]

end OSR.Rubi
