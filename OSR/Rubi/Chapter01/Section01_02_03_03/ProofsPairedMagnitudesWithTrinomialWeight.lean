module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors without restricting the surrounding trinomial and weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace Section01_02_03_03PairedMagnitudes
abbrev y := Expr.pow (v "x") (v "non2")
abbrev pair := paired (base "d1" "e1" y) (base "d2" "e2" y) (product "d1" "e1" "d2" "e2" y) (v "q")
abbrev trinomial := Expr.pow
  (add (add (v "a") (mul (v "b") (.pow (v "x") (v "n")))) (mul (v "c") (.pow (v "x") (v "n2")))) (v "p")

end Section01_02_03_03PairedMagnitudes
open Section01_02_03_03PairedMagnitudes

/-- Combine the magnitudes of the binomial factors without changing the other powers. -/
def rubi01_02_03_03Rule065CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_02_03_03Rule065CombinePairedMagnitudes"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:55"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul pair trinomial)]
  independent := rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)]
  priority := rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.priority
  description := "RUBI 1.2.3.3 #55: combine binomial magnitudes with the original trinomial power"
  provenance := rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.provenance

private theorem rubi01_02_03_03Rule065CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_03_03Rule065CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule065CombinePairedMagnitudes, rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting, pair, y, trinomial, paired, base, product, phase, magnitude, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hY, hA⟩, -, hB⟩, hT⟩ := hF
  have hEq : env "d1" * env "d2" + env "e1" * env "e2" * (P.pow x (env "non2"))^2 =
      (env "d1" + env "e1" * P.pow x (env "non2")) * (env "d2" + env "e2" * P.pow x (env "non2")) := by
    linear_combination -(P.pow x (env "non2")) * hc
  obtain ⟨ha, hb, da, db, dz, he⟩ := paired_values L S hEq hA hB
  refine ⟨⟨⟨⟨⟨⟨hY, ⟨hY, S.absDefined _⟩, ha⟩, da⟩,
    ⟨⟨hY, ⟨hY, S.absDefined _⟩, hb⟩, db⟩⟩, ⟨⟨hY, S.absDefined _⟩, dz⟩⟩, hT⟩, ?_⟩
  rw [he]

theorem rubi01_02_03_03Rule065CombinePairedMagnitudes_holds_real :
    rubi01_02_03_03Rule065CombinePairedMagnitudes.HoldsForAllExponents .real := rubi01_02_03_03Rule065CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "q" ∨ k = "non2" then 1/2 else if k = "n2" then 3
      else if k = "d1" ∨ k = "d2" ∨ k = "a" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_03_03Rule065CombinePairedMagnitudes.conditions ∧
    TermIsDefined .real .real env rubi01_02_03_03Rule065CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_03_03Rule065CombinePairedMagnitudes, rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im,
    Real.one_rpow, Complex.one_cpow]

theorem rubi01_02_03_03Rule065CombinePairedMagnitudes_holds_complex :
    rubi01_02_03_03Rule065CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule065CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "q" ∨ k = "non2" then 1/2 else if k = "n2" then 3
      else if k = "d1" ∨ k = "d2" ∨ k = "a" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_03_03Rule065CombinePairedMagnitudes.conditions ∧
    TermIsDefined .complex .complex env rubi01_02_03_03Rule065CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_03_03Rule065CombinePairedMagnitudes, rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im,
    Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
