module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules039To076
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules040To060
import OSR.Toolkit.WeightedPartialFractions

@[expose] public section
noncomputable section

/-! # Quartic partial fractions with all defined weight exponents

The power factors are common to both partial fractions. Their exponents
are unconstrained, including at zero order.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Partial fractions depend on the quartic, not on the powers in the numerator. -/
def rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents : CalculusRule := { rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:88"
  description := "Rubi 4.17.3.0 1.2.2.4 #59, partial fractions with any defined weight"
  conditions := [.ne (.var "c") (.int 0), .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.conditions rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.body rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.result rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hr0⟩ := hc
  obtain ⟨⟨hm, hq⟩, hQ⟩ := hF
  set r := I.root (b ^ 2 + -1 * 4 * a * c) 2 with er
  have hr2 : r ^ 2 = b ^ 2 + -1 * 4 * a * c := er ▸ L.root_sq _ hr
  have hprod : (b + -1 * r + 2 * c * x ^ 2) * (b + r + 2 * c * x ^ 2) =
      (4 * c) * (a + b * x ^ 2 + c * x ^ 4) := by linear_combination -hr2
  have hnum : 2 * c * r⁻¹ * (b + r + 2 * c * x ^ 2) +
      -1 * 2 * c * r⁻¹ * (b + -1 * r + 2 * c * x ^ 2) = 4 * c := by
    field_simp
    ring
  obtain ⟨h₁, h₂, heq⟩ := weighted_partial_fractions (mul_ne_zero (by norm_num) hc0) hQ hprod hnum
  exact ⟨⟨⟨⟨hm, hq⟩, hr, h₁⟩, ⟨hm, hq⟩, hr, h₂⟩,
    ⟨⟨hr, hr0⟩, hr, hr0⟩, heq⟩

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_real : rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.HoldsForAllExponents .real := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts : rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.HoldsOffAllCuts .complex := rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.withConstantsOffCut with id := "integration.rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts

/-- Partial fractions depend on the quartic, not on the powers in the numerator. -/
def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents : CalculusRule := { rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:89"
  description := "Rubi 4.17.3.0 1.2.2.4 #60, partial fractions with any defined weight"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)] }

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.conditions rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.body rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.result rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents, rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c at *
  obtain ⟨hr, hr0⟩ := hc
  obtain ⟨⟨hm, hq⟩, hQ⟩ := hF
  set r := I.root (-1 * a * c) 2 with er
  have hr2 : r ^ 2 = -1 * a * c := er ▸ L.root_sq _ hr
  have hc0 : c ≠ 0 := fun h => hr0 ((pow_eq_zero_iff two_ne_zero).mp (by rw [hr2, h, mul_zero]))
  have hprod : (r + -1 * c * x ^ 2) * (r + c * x ^ 2) =
      (-c) * (a + c * x ^ 4) := by linear_combination hr2
  have hn : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  have hnum : -1 * c * (2 * r)⁻¹ * (r + c * x ^ 2) +
      -1 * c * (2 * r)⁻¹ * (r + -1 * c * x ^ 2) = -c := by
    field_simp
    ring
  obtain ⟨h₁, h₂, heq⟩ := weighted_partial_fractions (neg_ne_zero.mpr hc0) hQ hprod hnum
  exact ⟨⟨⟨⟨hm, hq⟩, hr, h₁⟩, ⟨hm, hq⟩, hr, h₂⟩,
    ⟨⟨hr, hn⟩, hr, hn⟩, heq⟩

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_holds_real : rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.HoldsForAllExponents .real := rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_holds_off_all_cuts : rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.HoldsOffAllCuts .complex := rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.withConstantsOffCut with id := "integration.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_holds_off_all_cuts

def quarticWeightSample : String → ℝ
  | "a" => -4
  | "b" => 3
  | "q" => 0
  | _ => 1

theorem rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents_instance :
    (∀ c ∈ rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticWeightSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quarticWeightSample "x" 2) rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents.body ∧
    ¬ (∀ c ∈ rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticWeightSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents, quarticWeightSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
    simpa using (intValue?_intCast (α := ℝ) 2)
  · norm_num [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients, quarticWeightSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
  · intro h
    have hq := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_02_04Rule059XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients])
    norm_num [quarticWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hq

theorem rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents_instance :
    (∀ c ∈ rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticWeightSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update quarticWeightSample "x" 2) rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents.body ∧
    ¬ (∀ c ∈ rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real quarticWeightSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents, quarticWeightSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
    simpa using (intValue?_intCast (α := ℝ) 2)
  · norm_num [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAllWeightExponents, rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients, quarticWeightSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
  · intro h
    have hq := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_02_04Rule060XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients])
    norm_num [quarticWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hq

/-- Partial fractions depend on the quartic, not on the powers in the numerator. -/
def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents : CalculusRule := { rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:86"
  description := "Rubi 4.17.3.0 1.2.2.4 #39, partial fractions with any defined weight"
  conditions := [.ne (.var "c") (.int 0), .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.conditions rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.body rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.result rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hr0⟩ := hc
  obtain ⟨hm, hQ⟩ := hF
  set r := I.root (b ^ 2 + -1 * 4 * a * c) 2 with er
  have hr2 : r ^ 2 = b ^ 2 + -1 * 4 * a * c := er ▸ L.root_sq _ hr
  have hn : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  let u := b * 2⁻¹ + -1 * r * 2⁻¹ + c * x ^ 2
  let v := b * 2⁻¹ + r * 2⁻¹ + c * x ^ 2
  have hprod : u * v = c * (a + b * x ^ 2 + c * x ^ 4) := by
    dsimp [u, v]
    linear_combination -hr2 / 4
  have hnum : (e * 2⁻¹ + (2 * c * d + -1 * b * e) * (2 * r)⁻¹) * v +
      (e * 2⁻¹ + -1 * (2 * c * d + -1 * b * e) * (2 * r)⁻¹) * u = c * (d + e * x ^ 2) := by
    dsimp [u, v]
    field_simp
    ring
  obtain ⟨h₁, h₂, heq⟩ := partial_fractions_with_numerator hc0 hQ hprod hnum
  exact ⟨⟨⟨hm, hr, h₁⟩, hm, hr, h₂⟩, ⟨⟨hr, hn⟩, hr, hn⟩, heq⟩

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_real : rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.HoldsForAllExponents .real := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts : rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.HoldsOffAllCuts .complex := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.withConstantsOffCut with id := "integration.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_holds_off_all_cuts

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents_instance :
    (∀ c ∈ rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (Function.update quarticWeightSample "m" 0) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (Function.update quarticWeightSample "m" 0) "x" 2) rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents.body ∧
    ¬ (∀ c ∈ rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (Function.update quarticWeightSample "m" 0) c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents, Function.update, quarticWeightSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
    simpa using (intValue?_intCast (α := ℝ) 2)
  · norm_num [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAllWeightExponents, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, Function.update, quarticWeightSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
  · intro h
    have hm0 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients])
    norm_num [Function.update, quarticWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hm0

/-- Partial fractions depend on the quartic, not on the powers in the numerator. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents : CalculusRule := { rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:87"
  description := "Rubi 4.17.3.0 1.2.2.4 #40, partial fractions with any defined weight"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)] }

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.conditions rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.body rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.result rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "c" = c at *
  obtain ⟨hr, hr0⟩ := hc
  obtain ⟨hm, hQ⟩ := hF
  set r := I.root (-1 * a * c) 2 with er
  have hr2 : r ^ 2 = -1 * a * c := er ▸ L.root_sq _ hr
  have hc0 : c ≠ 0 := fun h => hr0 ((pow_eq_zero_iff two_ne_zero).mp (by rw [hr2, h, mul_zero]))
  have hprod : (r + -1 * c * x ^ 2) * (r + c * x ^ 2) =
      (-c) * (a + c * x ^ 4) := by linear_combination hr2
  have hn : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  have hnum : -1 * (e * 2⁻¹ + c * d * (2 * r)⁻¹) * (r + c * x ^ 2) +
      (e * 2⁻¹ + -1 * c * d * (2 * r)⁻¹) * (r + -1 * c * x ^ 2) = -c * (d + e * x ^ 2) := by
    field_simp
    ring
  obtain ⟨h₁, h₂, heq⟩ := partial_fractions_with_numerator (neg_ne_zero.mpr hc0) hQ hprod hnum
  exact ⟨⟨⟨hm, hr, h₁⟩, hm, hr, h₂⟩, ⟨⟨hr, hn⟩, hr, hn⟩, heq⟩

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_holds_real : rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.HoldsForAllExponents .real := rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_holds_off_all_cuts : rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.HoldsOffAllCuts .complex := rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.withConstantsOffCut with id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut" }

/-- The heads of `rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut`. -/
noncomputable def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_holds_off_all_cuts

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents_instance :
    (∀ c ∈ rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (Function.update quarticWeightSample "m" 0) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (Function.update quarticWeightSample "m" 0) "x" 2) rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents.body ∧
    ¬ (∀ c ∈ rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (Function.update quarticWeightSample "m" 0) c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents, Function.update, quarticWeightSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
    simpa using (intValue?_intCast (α := ℝ) 2)
  · norm_num [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAllWeightExponents, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients, Function.update, quarticWeightSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_intCast]
  · intro h
    have hm0 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients])
    norm_num [Function.update, quarticWeightSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hm0

end OSR.Rubi
