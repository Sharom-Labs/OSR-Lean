module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Binomial expansions using only the written slope -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision with
    id := "integration.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"
    conditions := [.ne (.var "b") (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision with
    id := "integration.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7"
    conditions := [.ne (.var "b") (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision with
    id := "integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
    conditions := [.ne (.var "b") (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.body
      OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.result OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.body
      OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.result OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision, rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.body
      OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.result OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions := by
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithoutDivision,
    productOfBinomialPowersPAndQTimesBinomial, productOfBinomialPowersKAndQ,
    powerOfBinomialInXPowerN, xPowerN,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions := by
  norm_num [rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, rubi01_01_03_05Rule006TwoBinomialPowersTimesBinomialReductionWithoutDivision,
    productOfBinomialPowersPAndQTimesBinomial, productOfBinomialPowersKAndQ,
    powerOfBinomialInXPowerN, xPowerN,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision.conditions := by
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivisionWithWrittenDivisors, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithoutDivision,
    productOfBinomialPowersPAndQTimesBinomial, productOfBinomialPowersKAndQ,
    powerOfBinomialInXPowerN, xPowerN,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
