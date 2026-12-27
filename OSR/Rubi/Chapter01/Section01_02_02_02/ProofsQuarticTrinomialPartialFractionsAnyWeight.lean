module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules032To033AndUnreleasedRule027
import OSR.Toolkit.WeightedPartialFractions

@[expose] public section
noncomputable section

/-! # Quartic trinomial partial fractions without a power-order test -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def quarticTrinomialWeightSample : String → ℝ
  | "a" => -4
  | "b" => 3
  | "m" => 0
  | _ => 1

/-- The common power weight does not enter the factorization of the denominator. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents : CalculusRule := { rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:33"
  description := "Rubi 4.17.3.0 1.2.2.2 #33, partial fractions with any defined weight"
  conditions := [.ne (.var "c") (.int 0), .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.conditions rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.body rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.result rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hr0⟩ := hc
  obtain ⟨hm, hQ⟩ := hF
  set r := I.root (b ^ 2 + -1 * 4 * a * c) 2 with er
  have hr2 : r ^ 2 = b ^ 2 + -1 * 4 * a * c := er ▸ L.root_sq _ hr
  let u := b * 2⁻¹ + -1 * r * 2⁻¹ + c * x ^ 2
  let v := b * 2⁻¹ + r * 2⁻¹ + c * x ^ 2
  have hprod : u * v = c * (a + b * x ^ 2 + c * x ^ 4) := by
    dsimp [u, v]
    linear_combination -hr2 / 4
  have hnum : (c * r⁻¹) * v + (-1 * (c * r⁻¹)) * u = c := by
    dsimp [u, v]
    field_simp
    ring
  obtain ⟨h₁, h₂, heq⟩ := weighted_partial_fractions (w := P.pow (d * x) m) hc0 hQ hprod hnum
  refine ⟨⟨⟨hm, hr, h₁⟩, hm, hr, h₂⟩, ⟨⟨hr, hr0⟩, hr, hr0⟩, ?_⟩
  simpa only [u, v, mul_assoc] using heq

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_real : rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.HoldsForAllExponents .real := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts : rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.HoldsOffAllCuts .complex := rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.withConstantsOffCut with id := "integration.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents_instance :
    (∀ c ∈ rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticTrinomialWeightSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quarticTrinomialWeightSample "x" 2) rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents.body ∧
    ¬ (∀ c ∈ rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticTrinomialWeightSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents, quarticTrinomialWeightSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real]
    simpa using (intValue?_intCast (α := ℝ) 2)
  · norm_num [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients, quarticTrinomialWeightSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real]
  · intro h
    have hm := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients])
    norm_num [quarticTrinomialWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hm

/-- The common power weight does not enter the factorization of the denominator. -/
def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents : CalculusRule := { rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:27"
  description := "RUBI 1.2.2.2 #27, partial fractions with any defined weight"
  conditions := [.ne (.var "c") (.int 0), .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.conditions rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.body rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.result rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hr0⟩ := hc
  obtain ⟨hm, hQ⟩ := hF
  set r := I.root (b ^ 2 + -1 * 4 * a * c) 2 with er
  have hr2 : r ^ 2 = b ^ 2 + -1 * 4 * a * c := er ▸ L.root_sq _ hr
  let u := b * 2⁻¹ + -1 * r * 2⁻¹ + c * x ^ 2
  let v := b * 2⁻¹ + r * 2⁻¹ + c * x ^ 2
  have hprod : u * v = c * (a + b * x ^ 2 + c * x ^ 4) := by
    dsimp [u, v]
    linear_combination -hr2 / 4
  have hnum : (c * r⁻¹) * v + (-1 * (c * r⁻¹)) * u = c := by
    dsimp [u, v]
    field_simp
    ring
  obtain ⟨h₁, h₂, heq⟩ := weighted_partial_fractions (w := P.pow (d * x) m) hc0 hQ hprod hnum
  refine ⟨⟨⟨hm, hr, h₁⟩, hm, hr, h₂⟩, ⟨⟨hr, hr0⟩, hr, hr0⟩, ?_⟩
  simpa only [u, v, mul_assoc] using heq

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_real : rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.HoldsForAllExponents .real := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts : rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.HoldsOffAllCuts .complex := rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.withConstantsOffCut with id := "integration.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts

theorem rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents_instance :
    (∀ c ∈ rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticTrinomialWeightSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quarticTrinomialWeightSample "x" 2) rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents.body ∧
    ¬ (∀ c ∈ rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticTrinomialWeightSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents, quarticTrinomialWeightSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real]
    simpa using (intValue?_intCast (α := ℝ) 2)
  · norm_num [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients, quarticTrinomialWeightSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real]
  · intro h
    have hm := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_02_02UnreleasedRule027XPowerOverQuarticTrinomialExpansionAnyCoefficients])
    norm_num [quarticTrinomialWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hm

end OSR.Rubi
