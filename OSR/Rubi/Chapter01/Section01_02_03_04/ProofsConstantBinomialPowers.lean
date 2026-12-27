module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.ConstantBinomialPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NestedMonomialPrimitive

@[expose] public noncomputable section

/-! # Integrate a scaled power when both binomial powers are constant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def constantBinomialPairDivisor : Expr := .app2 .add (.int 1) (.var "m")

def constantBinomialPairPrimitive (src : CalculusRule) (name : String) : CalculusRule :=
  { src with
    id := name
    shape := .antideriv
    conditions := [constantBinomialPowerCondition "e" "n" "q", constantBinomialPowerCondition "c" "n2" "p",
      .ne constantBinomialPairDivisor (.int 0)]
    result := .app2 .mul (.app2 .mul (.var "x") src.body) (.pow constantBinomialPairDivisor (.int (-1)))
    integrals := []
    excluded := []
    offCutComplex := []
    description := "Integrate a scaled power with two constant binomial factors" }

private theorem scaled_power_monomial_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {t f m : 𝕜}
    (h : P.powDefined (f * t) m) : HasDerivAt (fun v => P.pow (f * v) m) (m * P.pow (f * t) m / t) t := by
  have hD := K.hasDerivAt_comp_div (f := fun v => f * v) h ((hasDerivAt_id' t).const_mul f)
  exact hD.congr_deriv (by field_simp [left_ne_zero_of_mul (K.ne_zero _ _ h)])

def rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair : CalculusRule :=
  constantBinomialPairPrimitive rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting "integration.rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair"

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_real : rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.real
  simp [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, constantBinomialPairPrimitive, constantBinomialPairDivisor,
    constantBinomialPowerCondition, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    -eventually_and] at hc hF ⊢
  obtain ⟨hq, hp, hm⟩ := hc
  have ht := hF.self_of_nhds
  have hM := scaled_power_monomial_derivative K ht.1.1
  have hQ := constant_binomial_power_derivative K hq ht.1.2.1 ht.1.2.2
  have hP := constant_binomial_power_derivative K hp ht.2.1 ht.2.2
  have hW := (hM.fun_mul hQ).fun_mul hP
  rw [mul_zero, add_zero, mul_zero, add_zero] at hW
  refine ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hm⟩), hasDerivAt_monomial_primitive
    (right_ne_zero_of_mul (K.ne_zero _ _ ht.1.1)) hm (hW.congr_deriv (by ring))⟩

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_off_all_cuts : rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsOffAllCuts .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, constantBinomialPairPrimitive, constantBinomialPairDivisor,
    constantBinomialPowerCondition, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    -eventually_and] at hc hF ⊢
  obtain ⟨hq, hp, hm⟩ := hc
  have ht := hF.self_of_nhds
  have hM := scaled_power_monomial_derivative K ht.1.1
  have hQ := constant_binomial_power_derivative K hq ht.1.2.1 ht.1.2.2
  have hP := constant_binomial_power_derivative K hp ht.2.1 ht.2.2
  have hW := (hM.fun_mul hQ).fun_mul hP
  rw [mul_zero, add_zero, mul_zero, add_zero] at hW
  refine ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hm⟩), hasDerivAt_monomial_primitive
    (right_ne_zero_of_mul (K.ne_zero _ _ ht.1.1)) hm (hW.congr_deriv (by ring))⟩

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_complex : rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_off_all_cuts

def constantBinomialPairSample (k : String) : ℝ :=
  if k = "n" ∨ k = "n2" then 0 else 1

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_instance :
    let r := rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real constantBinomialPairSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real constantBinomialPairSample r.body := by
  norm_num [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, constantBinomialPairPrimitive, constantBinomialPairDivisor,
    constantBinomialPowerCondition, constantBinomialPairSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.rpow_zero]

def rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair : CalculusRule :=
  constantBinomialPairPrimitive rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting "integration.rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair"

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_real : rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_real

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_complex : rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_off_all_cuts

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_instance :
    let r := rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real constantBinomialPairSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real constantBinomialPairSample r.body :=
  rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingConstantBinomialPair_instance

end OSR.Rubi
