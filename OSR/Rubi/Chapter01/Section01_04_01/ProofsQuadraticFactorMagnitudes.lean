module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Factor quadratics by carrying the phases of the original powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace QuadraticFactorMagnitudes

abbrev x := v "x"
abbrev firstLinear := base "c" "d" x
abbrev firstQuadratic := add (v "a") (mul (v "b") (sqExpr x))
abbrev firstCofactor := mul (mul (v "b") (inv (sqExpr (v "d"))))
  (add (mul (v "d") x) (mul (.int (-1)) (v "c")))
abbrev secondLinear := base "d" "e" x
abbrev secondQuadratic := add (base "a" "b" x) (mul (v "c") (sqExpr x))
abbrev secondCofactor := mul (inv (v "e"))
  (add (v "b") (mul (v "c") (add x (mul (.int (-1)) (mul (v "d") (inv (v "e")))))))

end QuadraticFactorMagnitudes
open QuadraticFactorMagnitudes

/-- Use the factor equation without dividing by the constant term of the linear factor. -/
def rubi01_04_01Rule001TransferQuadraticPowerMagnitude : CalculusRule :=
  { rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_04_01Rule001TransferQuadraticPowerMagnitude"
    integrals := [("I1", mul (v "u") (merged firstLinear firstQuadratic firstCofactor (v "n") (v "p")))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "d") (.int 0)] }

/-- The cofactor is obtained from the slope and the two leading coefficients, even when `d = 0`. -/
def rubi01_04_01Rule002TransferQuadraticPowerMagnitude : CalculusRule :=
  { rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_04_01Rule002TransferQuadraticPowerMagnitude"
    integrals := [("I1", mul (v "u") (merged secondLinear secondQuadratic secondCofactor (v "q") (v "p")))]
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
      .ne (.var "e") (.int 0)] }

private theorem first_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_04_01Rule001TransferQuadraticPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule001TransferQuadraticPowerMagnitude, rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting,
    merged, phase, magnitude, firstLinear, firstQuadratic, firstCofactor, base, sqExpr, inv, x] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hrel, hd⟩ := hc
  obtain ⟨hu, hz⟩ := hF
  have eq : env "a" + env "b" * t^2 = (env "c" + env "d" * t) *
      (env "b" * (env "d"^2)⁻¹ * (env "d" * t + -1 * env "c")) := by
    field_simp
    linear_combination hrel
  obtain ⟨ha, hb, hpa, hpb, hpc, hpd, val⟩ := values L S eq hu hz
  refine ⟨?_, ?_⟩
  · exact ⟨⟨⟨⟨S.absDefined _, ha⟩, hpa⟩, ⟨⟨S.absDefined _, hb⟩, hpb⟩⟩,
    ⟨S.absDefined _, Or.inr hpc⟩, ⟨pow_ne_zero 2 hd, S.absDefined _⟩, hpd⟩
  · rw [val]; ring

private theorem second_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_04_01Rule002TransferQuadraticPowerMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule002TransferQuadraticPowerMagnitude, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,
    merged, phase, magnitude, secondLinear, secondQuadratic, secondCofactor, base, sqExpr, inv, x] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hrel, he⟩ := hc
  obtain ⟨hu, hz⟩ := hF
  have eq : env "a" + env "b" * t + env "c" * t^2 = (env "d" + env "e" * t) *
      ((env "e")⁻¹ * (env "b" + env "c" * (t + -1 * (env "d" * (env "e")⁻¹)))) := by
    field_simp
    linear_combination hrel
  obtain ⟨ha, hb, hpa, hpb, hpc, hpd, val⟩ := values L S eq hu hz
  refine ⟨?_, ?_⟩
  · exact ⟨⟨⟨⟨S.absDefined _, ha⟩, hpa⟩, ⟨⟨S.absDefined _, hb⟩, hpb⟩⟩,
    ⟨S.absDefined _, Or.inr hpc⟩, ⟨⟨he, he⟩, S.absDefined _⟩, hpd⟩
  · rw [val]; ring

theorem rubi01_04_01Rule001TransferQuadraticPowerMagnitude_holds_real :
    rubi01_04_01Rule001TransferQuadraticPowerMagnitude.HoldsForAllExponents .real :=
  first_holds InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "p" then 1/2 else
      if k = "b" ∨ k = "d" ∨ k = "e" ∨ k = "u" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_04_01Rule001TransferQuadraticPowerMagnitude.conditions ∧
      TermIsDefined .real .real env rubi01_04_01Rule001TransferQuadraticPowerMagnitude.body := by
  norm_num [rubi01_04_01Rule001TransferQuadraticPowerMagnitude, rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting, firstLinear, firstQuadratic, secondLinear, secondQuadratic, base, sqExpr,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_04_01Rule001TransferQuadraticPowerMagnitude_holds_complex :
    rubi01_04_01Rule001TransferQuadraticPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  first_holds InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "p" then 1/2 else
      if k = "b" ∨ k = "d" ∨ k = "e" ∨ k = "u" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_04_01Rule001TransferQuadraticPowerMagnitude.conditions ∧
      TermIsDefined .complex .complex env rubi01_04_01Rule001TransferQuadraticPowerMagnitude.body := by
  norm_num [rubi01_04_01Rule001TransferQuadraticPowerMagnitude, rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting, firstLinear, firstQuadratic, secondLinear, secondQuadratic, base, sqExpr,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_04_01Rule002TransferQuadraticPowerMagnitude_holds_real :
    rubi01_04_01Rule002TransferQuadraticPowerMagnitude.HoldsForAllExponents .real :=
  second_holds InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "p" then 1/2 else
      if k = "b" ∨ k = "e" ∨ k = "u" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_04_01Rule002TransferQuadraticPowerMagnitude.conditions ∧
      TermIsDefined .real .real env rubi01_04_01Rule002TransferQuadraticPowerMagnitude.body := by
  norm_num [rubi01_04_01Rule002TransferQuadraticPowerMagnitude, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting, firstLinear, firstQuadratic, secondLinear, secondQuadratic, base, sqExpr,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_04_01Rule002TransferQuadraticPowerMagnitude_holds_complex :
    rubi01_04_01Rule002TransferQuadraticPowerMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  second_holds InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "p" then 1/2 else
      if k = "b" ∨ k = "e" ∨ k = "u" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_04_01Rule002TransferQuadraticPowerMagnitude.conditions ∧
      TermIsDefined .complex .complex env rubi01_04_01Rule002TransferQuadraticPowerMagnitude.body := by
  norm_num [rubi01_04_01Rule002TransferQuadraticPowerMagnitude, rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting, firstLinear, firstQuadratic, secondLinear, secondQuadratic, base, sqExpr,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
