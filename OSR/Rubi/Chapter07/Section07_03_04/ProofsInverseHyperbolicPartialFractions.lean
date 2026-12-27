module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules115To116

@[expose] public section
noncomputable section

/-! # Partial fractions for a squared quadratic with an inverse hyperbolic weight

The weight is identical in both integrands, so its exponent need not be an integer.
Only the square root in the partial fractions and the constant denominator must exist.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem squared_quadratic_partial_fractions [CharZero 𝕜]
    {d e r x : 𝕜} (hd : d ≠ 0) (hr : r ≠ 0) (he : d * r ^ 2 = -e)
    (hq : (d + e * x ^ 2) ^ 2 ≠ 0) (w : 𝕜) :
    (1 + -1 * r * x) ^ 2 ≠ 0 ∧ (1 + r * x) ^ 2 ≠ 0 ∧ 4 * d ^ 2 * r ≠ 0 ∧
    1 * (4 * d ^ 2 * r)⁻¹ * (w * ((1 + -1 * r * x) ^ 2)⁻¹) +
      -1 * 1 * (4 * d ^ 2 * r)⁻¹ * (w * ((1 + r * x) ^ 2)⁻¹) =
      x * w * (((d + e * x ^ 2) ^ 2)⁻¹) := by
  have hf : d + e * x ^ 2 = d * (1 + -1 * r * x) * (1 + r * x) := by
    linear_combination x ^ 2 * he
  have hm : 1 + -1 * r * x ≠ 0 := fun h => hq (by rw [hf, h, mul_zero, zero_mul, zero_pow]; norm_num)
  have hp : 1 + r * x ≠ 0 := fun h => hq (by rw [hf, h, mul_zero, zero_pow]; norm_num)
  refine ⟨pow_ne_zero _ hm, pow_ne_zero _ hp,
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) hr, ?_⟩
  rw [hf]
  generalize hM : 1 + -1 * r * x = m at *
  generalize hP : 1 + r * x = n at *
  field_simp
  subst m n
  ring

/-- The unchanged inverse hyperbolic weight can have any defined exponent. -/
def rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents : CalculusRule := { rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAnyCoefficients with
  id := "integration.rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:125"
  description := "Rubi 4.17.3.0 7.3.4 #115, partial fractions with any defined weight"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
      (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0)] }

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.conditions rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.body rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.result rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents, rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  obtain ⟨⟨hd, hr⟩, hnr⟩ := hc
  obtain ⟨⟨ha, hw⟩, hq⟩ := hF
  let r := I.root (-1 * env "e" * (env "d")⁻¹) 2
  have he : env "d" * r ^ 2 = -env "e" := by
    dsimp [r]
    rw [L.root_sq _ hr]
    field_simp
  obtain ⟨hm, hp, hden, eq⟩ := squared_quadratic_partial_fractions hd hnr he hq _
  exact ⟨⟨⟨⟨ha, hw⟩, ⟨hd, hr⟩, hm⟩, ⟨ha, hw⟩, ⟨hd, hr⟩, hp⟩,
    ⟨⟨⟨hd, hr⟩, hden⟩, ⟨hd, hr⟩, hden⟩, eq⟩

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_holds_real : rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.HoldsForAllExponents .real := rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_holds_off_all_cuts : rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.HoldsOffAllCuts .complex := rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.withConstantsOffCut with id := "integration.rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut" }

/-- The heads of `rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut`. -/
noncomputable def rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_holds_off_all_cuts

/-- The unchanged inverse hyperbolic weight can have any defined exponent. -/
def rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents : CalculusRule := { rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAnyCoefficients with
  id := "integration.rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:126"
  description := "Rubi 4.17.3.0 7.3.4 #116, partial fractions with any defined weight"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
      (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0)] }

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.conditions rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.body rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.result rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents, rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  obtain ⟨⟨hd, hr⟩, hnr⟩ := hc
  obtain ⟨⟨⟨hn, ha⟩, hw⟩, hq⟩ := hF
  let r := I.root (-1 * env "e" * (env "d")⁻¹) 2
  have he : env "d" * r ^ 2 = -env "e" := by
    dsimp [r]
    rw [L.root_sq _ hr]
    field_simp
  obtain ⟨hm, hp, hden, eq⟩ := squared_quadratic_partial_fractions hd hnr he hq _
  exact ⟨⟨⟨⟨⟨hn, ha⟩, hw⟩, ⟨hd, hr⟩, hm⟩, ⟨⟨hn, ha⟩, hw⟩, ⟨hd, hr⟩, hp⟩,
    ⟨⟨⟨hd, hr⟩, hden⟩, ⟨hd, hr⟩, hden⟩, eq⟩

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_holds_real : rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.HoldsForAllExponents .real := rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_holds_off_all_cuts : rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.HoldsOffAllCuts .complex := rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.withConstantsOffCut with id := "integration.rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut" }

/-- The heads of `rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut`. -/
noncomputable def rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponentsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_holds_off_all_cuts

noncomputable def inverseHyperbolicPartialFractionsSample : String → ℝ
  | "a" => 4
  | "b" => 2
  | "d" => 3
  | "e" => -3
  | "p" => -(1 / 2)
  | _ => 1

private theorem artanh_half_pos_at_partial_fraction_sample : 0 < Real.artanh (1 / 2) := by
  rw [Real.artanh_eq_half_log (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)]
  norm_num
  positivity


theorem rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents_instance :
    (∀ c ∈ rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicPartialFractionsSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update inverseHyperbolicPartialFractionsSample "x" (1 / 2)) rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansion.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicPartialFractionsSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by
    have := artanh_half_pos_at_partial_fraction_sample
    positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAllExponents, rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansionAnyCoefficients, rubi07_03_04Rule115XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredExpansion, inverseHyperbolicPartialFractionsSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  · exact intValue?_intCast (α := ℝ) 2
  · exact Or.inl hp

theorem rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents_instance :
    (∀ c ∈ rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicPartialFractionsSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update inverseHyperbolicPartialFractionsSample "x" 2) rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansion.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicPartialFractionsSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by
    have := artanh_half_pos_at_partial_fraction_sample
    positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAllExponents, rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansionAnyCoefficients, rubi07_03_04Rule116XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredExpansion, inverseHyperbolicPartialFractionsSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  · exact intValue?_intCast (α := ℝ) 2
  · exact Or.inl hp

end OSR.Rubi
