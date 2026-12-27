module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Balancing a shared linear factor without changing either power's phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace BinomialSharedRootMagnitude

abbrev linear := add (v "d") (mul (v "e") (v "x"))
abbrev quadratic := add (v "a") (mul (v "c") (.pow (v "x") (.int 2)))
abbrev complement :=
  mul (add (mul (.int (-1)) (mul (v "c") (v "d"))) (mul (mul (v "c") (v "e")) (v "x")))
    (inv (.pow (v "e") (.int 2)))

end BinomialSharedRootMagnitude
open BinomialSharedRootMagnitude

/-- RUBI 4.16 1.2.1.2 #48: combine the magnitudes, leaving the phases at the original bases. -/
def rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude : CalculusRule := {
  rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude"
  integrals := [("I1", merged linear quadratic complement (v "m") (v "p"))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  description := "Rubi 4.16 1.2.1.2 #48, common-root magnitude"
}

private theorem rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude, rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting, merged, linear, phase, magnitude, complement] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, zero_mul, add_zero, zero_add] at ⊢
  obtain ⟨hu, hq⟩ := hF
  obtain ⟨h, he⟩ := hc
  have he2 := pow_ne_zero 2 he
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  let t := (-1 * (c*d) + c*e*x) * (e^2)⁻¹
  have hfac : a + c*x^2 = (d+e*x)*t := by
    dsimp [t]
    field_simp
    linear_combination h
  obtain ⟨hu0, hq0, phu, phq, hm, ht, eq⟩ := values L S hfac hu hq
  refine ⟨⟨⟨⟨⟨S.absDefined _, hu0⟩, phu⟩, ⟨⟨S.absDefined _, hq0⟩, phq⟩⟩,
    ⟨S.absDefined _, hm⟩, ⟨⟨he2, S.absDefined _⟩, ht⟩⟩, ?_⟩
  rw [eq]

theorem rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude_holds_real : rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude_holds_complex : rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

/-- Both original bases are positive at x = 2 even though a is negative and p is not an integer. -/
private theorem shared_root_negative_constant_applies_real :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2
      else if k = "p" then 1/2 else if k = "m" then 1/3 else 1
    let r := rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude
    AllConditionsHold .real .real env r.conditions ∧ TermIsDefined .real .real env r.body := by
  norm_num [rubi01_02_01_02Version4_16Rule048TransferPowerOnSharedRootMagnitude, rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
