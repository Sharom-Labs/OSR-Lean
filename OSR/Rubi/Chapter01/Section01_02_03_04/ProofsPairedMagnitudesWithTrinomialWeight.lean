module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors without restricting the surrounding trinomial and weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

private theorem real_laws (E : HeadInterpretation ℝ) :
    Laws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  absDefined := MagnitudePowerTransfer.real.absDefined
  absMul := MagnitudePowerTransfer.real.absMul
  pos := MagnitudePowerTransfer.real.pos
  powPos := MagnitudePowerTransfer.real.powPos
  split := MagnitudePowerTransfer.real.split
  mulPow := MagnitudePowerTransfer.real.mulPow
  addPow := MagnitudePowerTransfer.real.addPow

private theorem complex_laws (E : HeadInterpretation ℂ) :
    Laws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  absDefined := MagnitudePowerTransfer.complex.absDefined
  absMul := MagnitudePowerTransfer.complex.absMul
  pos := MagnitudePowerTransfer.complex.pos
  powPos := MagnitudePowerTransfer.complex.powPos
  split := MagnitudePowerTransfer.complex.split
  mulPow := MagnitudePowerTransfer.complex.mulPow
  addPow := MagnitudePowerTransfer.complex.addPow

namespace Section01_02_03_04PairedMagnitudes
abbrev y := Expr.pow (v "x") (v "non2")
abbrev pair := paired (base "d1" "e1" y) (base "d2" "e2" y) (product "d1" "e1" "d2" "e2" y) (v "q")
abbrev trinomial := Expr.pow
  (add (add (v "a") (mul (v "b") (.pow (v "x") (v "n")))) (mul (v "c") (.pow (v "x") (v "n2")))) (v "p")
abbrev weight := Expr.pow (mul (v "f") (v "x")) (.fn "m" (.args [v "x"]))

end Section01_02_03_04PairedMagnitudes
open Section01_02_03_04PairedMagnitudes

/-- Combine the magnitudes of the binomial factors without changing the other powers. -/
def rubi01_02_03_04Rule116CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_02_03_04Rule116CombinePairedMagnitudes"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:104"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (mul weight pair) trinomial)]
  independent := rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)]
  priority := rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.priority
  description := "RUBI 1.2.3.4 #104: combine binomial magnitudes with the original trinomial power"
  provenance := rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.provenance

/-- This rule needs no registered meaning for the unchanged weight head. -/

def rubi01_02_03_04Rule116CombinePairedMagnitudes.heads : List HeadSemantics := []

private theorem rubi01_02_03_04Rule116CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_03_04Rule116CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule116CombinePairedMagnitudes, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting, pair, y, trinomial, weight, paired, base, product, phase, magnitude, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hM, hY, hA⟩, -, hB⟩, hT⟩ := hF
  have hEq : env "d1" * env "d2" + env "e1" * env "e2" * (P.pow x (env "non2"))^2 =
      (env "d1" + env "e1" * P.pow x (env "non2")) * (env "d2" + env "e2" * P.pow x (env "non2")) := by
    linear_combination -(P.pow x (env "non2")) * hc
  obtain ⟨ha, hb, da, db, dz, he⟩ := paired_values L S hEq hA hB
  refine ⟨⟨⟨hM, ⟨⟨⟨⟨hY, ⟨hY, S.absDefined _⟩, ha⟩, da⟩,
    ⟨⟨hY, ⟨hY, S.absDefined _⟩, hb⟩, db⟩⟩, ⟨⟨hY, S.absDefined _⟩, dz⟩⟩⟩, hT⟩, ?_⟩
  rw [he]
  ring

theorem rubi01_02_03_04Rule116CombinePairedMagnitudes_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule116CombinePairedMagnitudes.heads rubi01_02_03_04Rule116CombinePairedMagnitudes .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule116CombinePairedMagnitudes.heads], fun E _ => ?_⟩
  exact rubi01_02_03_04Rule116CombinePairedMagnitudes_holds_of_laws (InterpretationLaws.realWithHeads E) (real_laws E)

example :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun k => if k = "q" ∨ k = "non2" then 1/2 else if k = "n2" then 3
      else if k = "d1" ∨ k = "d2" ∨ k = "a" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rubi01_02_03_04Rule116CombinePairedMagnitudes.conditions ∧
    TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rubi01_02_03_04Rule116CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_03_04Rule116CombinePairedMagnitudes, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im,
    Real.one_rpow, Complex.one_cpow]

theorem rubi01_02_03_04Rule116CombinePairedMagnitudes_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule116CombinePairedMagnitudes.heads rubi01_02_03_04Rule116CombinePairedMagnitudes .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule116CombinePairedMagnitudes.heads], fun E _ => ?_⟩
  exact rubi01_02_03_04Rule116CombinePairedMagnitudes_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_laws E)

example :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "q" ∨ k = "non2" then 1/2 else if k = "n2" then 3
      else if k = "d1" ∨ k = "d2" ∨ k = "a" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env rubi01_02_03_04Rule116CombinePairedMagnitudes.conditions ∧
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env rubi01_02_03_04Rule116CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_03_04Rule116CombinePairedMagnitudes, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im,
    Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
