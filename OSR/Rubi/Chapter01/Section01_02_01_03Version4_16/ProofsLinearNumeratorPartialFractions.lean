module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
public import OSR.Toolkit.QuadraticFractionExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Explicit partial fractions of fixed weighted quadratic denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- RUBI 1.2.1.3 #39: split the reciprocal over distinct roots without restricting the weight. -/
def rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions : CalculusRule :=
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c"))
  { rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated with
    id := "integration.rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", quadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.int 0) (.var "c") (.var "f") (.var "g") r)]
    offCutComplex := []
    description := "Split the fixed quadratic into two simple fractions, leaving the weight unchanged"
    conditions := [.ne (.var "c") (.int 0), .ne r (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (R : QuadraticFractionRootLaw I) :
    rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions, rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  let r := quadraticFractionCoefficientRoot (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c"))
  have hR := R.sq _ hr.1
  have hrd : DefinedWithPowers I P ρ r := by
    simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hr.1
  have hpf := quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.int 0)) (c := (.var "c")) (f := (.var "f")) (g := (.var "g")) (r := r) L
    ⟨hW, hY, trivial, trivial, trivial, trivial, hrd⟩
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      convert hR using 1; ring)
    (by
      simp only [ρ, r, quadraticFractionCoefficientRoot, quadraticFractionDiscriminant]
      read_powers
      simp only [L.pow.pow_two]
      exact hr.2)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions_holds_real : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.real QuadraticFractionRootLaw.real

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions_holds_complex : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex QuadraticFractionRootLaw.complex

/-- RUBI 1.2.1.3 #39: split the first and second powers of the repeated divisor. -/
def rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated with
    id := "integration.rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions"
    result := .var "I1"
    integrals := [("I1", repeatedQuadraticFractionExpansion
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.var "x") (.int 0) (.var "c") (.var "f") (.var "g"))]
    offCutComplex := []
    description := "Separate the first and second powers of the repeated linear divisor"
    conditions := [.ne (.var "c") (.int 0), .eq (quadraticFractionDiscriminant (.var "a") (.int 0) (.var "c")) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions, rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated] at hc hd ⊢
  have h := hc _ List.mem_cons_self
  have hr := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [quadraticFractionCoefficientRoot, quadraticFractionDiscriminant] at hr
  read_powers at h hr hd
  simp only [toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_two, zero_add, zero_mul, false_imp_iff, true_or, two_ne_zero] at h hr hd
  have hQ := hd.2.elim id (L.pow.ne_zero _ _)
  let ρ := Function.update env "x" t
  have hY : DefinedWithPowers I P ρ (.var "x") := by
    simp only [ρ]
    read_powers
  have hW : DefinedWithPowers I P ρ (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) := by
    simp only [ρ]
    read_powers
    simpa [toInt_ofNat, L.pow.pow_two] using hd.1
  have hpf := repeated_quadratic_fraction_expansion_read (ρ := ρ) (W := _) (y := _)
    (a := .var "a") (b := (.int 0)) (c := (.var "c")) (f := (.var "f")) (g := (.var "g")) L
    ⟨hW, hY, trivial, trivial, trivial, trivial⟩
    (by
      simp only [ρ]
      read_powers
      linear_combination hr)
    (by simpa [ρ, evalWithPowers] using h)
    (by
      simp only [ρ]
      read_powers
      simpa [L.pow.pow_two] using hQ)
  refine ⟨hpf.1, hpf.2.trans ?_⟩
  simp only [ρ]
  read_powers
  simp [L.pow.pow_two, L.pow.pow_neg_one, mul_assoc]

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions_holds_real : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions_holds_complex : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithRepeatedQuadraticPartialFractions_holds_of_laws InterpretationLaws.complex

/-- For a constant denominator, divide the two numerator terms by the same constant. -/
def rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated with
    id := "integration.rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator"
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))
      (.app2 .add (.app2 .mul (.var "f") (.pow (.var "a") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "a") (.int (-1)))) (.var "x"))))]
    description := "Divide the two affine numerator terms by the constant denominator"
    conditions := [.eq (.var "c") (.int 0)] }

private theorem holds_linear_over_constant {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  simp only [rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator,
    rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated] at hc hd ⊢
  have hz := hc _ List.mem_cons_self
  read_powers at hz hd ⊢
  simp only [hz, zero_mul, add_zero, toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
    forall_const, true_and, L.pow.pow_neg_one, false_imp_iff, true_or, or_true] at hd ⊢
  exact ⟨⟨hd.1, hd.2, hd.2⟩, by ring⟩

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator_holds_real :
    rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator.HoldsForAllExponents .real :=
  holds_linear_over_constant .real

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator_holds_complex :
    rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedWithConstantDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  holds_linear_over_constant .complex

end OSR.Rubi
