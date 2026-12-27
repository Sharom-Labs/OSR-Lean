module

public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Scale a monomial by its constant magnitude without changing its phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- The original sine or cosine binomial weight, with no powers split. -/
def Section04_01_12.monomialMagnitudeTrigWeight (op : UnaryOperation) : Expr :=
  .pow (add (v "a") (mul (v "b") (.app1 op (add (v "c") (mul (v "d") (.pow (v "x") (v "n"))))))) (v "p")

private theorem monomial_magnitude_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (mul (.pow (mul (v "e") (v "x")) (v "m")) W)
      (mul (.pow (magnitude (v "e")) (v "m")) (v "I1"))
      [("I1", mul (normalized (v "e") (v "x") (v "m")) W)] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, hw⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hm
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "e")) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨⟨S.absDefined _, h0⟩, hp⟩, ⟨S.absDefined _, hb⟩⟩, hw⟩, ⟨S.absDefined _, ha⟩, ?_⟩
  rw [zero_add, ← mul_assoc, he]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_01_12Rule031ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting with
    id := "integration.rubi04_01_12Rule031ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:29"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (Section04_01_12.monomialMagnitudeTrigWeight .sin))]
    conditions := [] }

theorem rubi04_01_12Rule031ExtractMonomialMagnitude_holds_real :
    rubi04_01_12Rule031ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real (Section04_01_12.monomialMagnitudeTrigWeight .sin)

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_12Rule031ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_12Rule031ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule031ExtractMonomialMagnitude, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_01_12Rule031ExtractMonomialMagnitude_holds_complex :
    rubi04_01_12Rule031ExtractMonomialMagnitude.HoldsForAllExponents .complex :=
  monomial_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (Section04_01_12.monomialMagnitudeTrigWeight .sin)

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_12Rule031ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_12Rule031ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule031ExtractMonomialMagnitude, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_01_12Rule032ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting with
    id := "integration.rubi04_01_12Rule032ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:30"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (Section04_01_12.monomialMagnitudeTrigWeight .cos))]
    conditions := [] }

theorem rubi04_01_12Rule032ExtractMonomialMagnitude_holds_real :
    rubi04_01_12Rule032ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real (Section04_01_12.monomialMagnitudeTrigWeight .cos)

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_12Rule032ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_12Rule032ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule032ExtractMonomialMagnitude, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_01_12Rule032ExtractMonomialMagnitude_holds_complex :
    rubi04_01_12Rule032ExtractMonomialMagnitude.HoldsForAllExponents .complex :=
  monomial_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (Section04_01_12.monomialMagnitudeTrigWeight .cos)

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_12Rule032ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_12Rule032ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule032ExtractMonomialMagnitude, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_01_12Rule067ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting with
    id := "integration.rubi04_01_12Rule067ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:59"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (Section04_01_12.monomialMagnitudeTrigWeight .sin))]
    conditions := [] }

theorem rubi04_01_12Rule067ExtractMonomialMagnitude_holds_real :
    rubi04_01_12Rule067ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real (Section04_01_12.monomialMagnitudeTrigWeight .sin)

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_12Rule067ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_12Rule067ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule067ExtractMonomialMagnitude, rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_01_12Rule067ExtractMonomialMagnitude_holds_complex :
    rubi04_01_12Rule067ExtractMonomialMagnitude.HoldsForAllExponents .complex :=
  monomial_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (Section04_01_12.monomialMagnitudeTrigWeight .sin)

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_12Rule067ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_12Rule067ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule067ExtractMonomialMagnitude, rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_01_12Rule068ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting with
    id := "integration.rubi04_01_12Rule068ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:60"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (Section04_01_12.monomialMagnitudeTrigWeight .cos))]
    conditions := [] }

theorem rubi04_01_12Rule068ExtractMonomialMagnitude_holds_real :
    rubi04_01_12Rule068ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real (Section04_01_12.monomialMagnitudeTrigWeight .cos)

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_12Rule068ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_12Rule068ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule068ExtractMonomialMagnitude, rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_01_12Rule068ExtractMonomialMagnitude_holds_complex :
    rubi04_01_12Rule068ExtractMonomialMagnitude.HoldsForAllExponents .complex :=
  monomial_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (Section04_01_12.monomialMagnitudeTrigWeight .cos)

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_12Rule068ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_12Rule068ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule068ExtractMonomialMagnitude, rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_01_12Rule071ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting with
    id := "integration.rubi04_01_12Rule071ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:63"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (Section04_01_12.monomialMagnitudeTrigWeight .sin))]
    conditions := [] }

theorem rubi04_01_12Rule071ExtractMonomialMagnitude_holds_real :
    rubi04_01_12Rule071ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real (Section04_01_12.monomialMagnitudeTrigWeight .sin)

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_12Rule071ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_12Rule071ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule071ExtractMonomialMagnitude, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_01_12Rule071ExtractMonomialMagnitude_holds_complex :
    rubi04_01_12Rule071ExtractMonomialMagnitude.HoldsForAllExponents .complex :=
  monomial_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (Section04_01_12.monomialMagnitudeTrigWeight .sin)

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_12Rule071ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_12Rule071ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule071ExtractMonomialMagnitude, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Extract only the magnitude of `e`; the trigonometric weight is unchanged. -/
def rubi04_01_12Rule072ExtractMonomialMagnitude : CalculusRule :=
  { rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting with
    id := "integration.rubi04_01_12Rule072ExtractMonomialMagnitude"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:64"
    result := mul (.pow (magnitude (v "e")) (v "m")) (v "I1")
    integrals := [("I1", mul (normalized (v "e") (v "x") (v "m")) (Section04_01_12.monomialMagnitudeTrigWeight .cos))]
    conditions := [] }

theorem rubi04_01_12Rule072ExtractMonomialMagnitude_holds_real :
    rubi04_01_12Rule072ExtractMonomialMagnitude.HoldsForAllExponents .real :=
  monomial_magnitude_holds InterpretationLaws.real MagnitudePowerTransfer.real (Section04_01_12.monomialMagnitudeTrigWeight .cos)

example :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .real .real env rubi04_01_12Rule072ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .real .real env rubi04_01_12Rule072ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule072ExtractMonomialMagnitude, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi04_01_12Rule072ExtractMonomialMagnitude_holds_complex :
    rubi04_01_12Rule072ExtractMonomialMagnitude.HoldsForAllExponents .complex :=
  monomial_magnitude_holds InterpretationLaws.complex MagnitudePowerTransfer.complex (Section04_01_12.monomialMagnitudeTrigWeight .cos)

example :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" then 0 else if k = "m" then 2⁻¹ else 1
    AllConditionsHold .complex .complex env rubi04_01_12Rule072ExtractMonomialMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_12Rule072ExtractMonomialMagnitude.body := by
  norm_num [rubi04_01_12Rule072ExtractMonomialMagnitude, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
