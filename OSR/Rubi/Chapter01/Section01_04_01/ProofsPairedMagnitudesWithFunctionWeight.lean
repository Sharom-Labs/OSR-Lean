module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors without restricting the surrounding function -/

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

namespace FunctionPairedMagnitude
abbrev y := Expr.pow (v "x") (v "non2")
abbrev u := Expr.fn "u" (.args [v "x"])
abbrev factors := paired (base "a1" "b1" y) (base "a2" "b2" y) (product "a1" "b1" "a2" "b2" y) (v "p")
abbrev crossTerm : Condition :=
  .eq (add (mul (v "a2") (v "b1")) (mul (v "a1") (v "b2"))) (.int 0)

end FunctionPairedMagnitude
open FunctionPairedMagnitude

private theorem paired_identity {𝕜 : Type} [Field 𝕜] {a b c d y : 𝕜}
    (h : c*b + a*d = 0) : a*c + b*d*y^2 = (a+b*y)*(c+d*y) := by
  linear_combination -y*h

/-- Only the two binomial magnitudes are combined; the surrounding function is unchanged. -/
def rubi01_04_01Rule044CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_04_01Rule044CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:74"
  shape := .antiderivRec; x := "x"
  body := rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (mul u factors) (.pow (base "c" "d" (.pow (v "x") (v "n"))) (v "q")))]
  independent := rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)]
  priority := rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.priority
  description := "RUBI 1.1.3.4 #74: combine binomial magnitudes under an arbitrary weight"
  provenance := rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.provenance

/-- No special head meanings are needed for this variant. -/
def rubi01_04_01Rule044CombinePairedMagnitudes.heads : List HeadSemantics := []

private theorem rubi01_04_01Rule044CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_04_01Rule044CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule044CombinePairedMagnitudes, rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting, factors, u, y, crossTerm, paired, base, product, phase, magnitude, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hF, hY, hA⟩, -, hB⟩, hW⟩ := hF
  obtain ⟨ha, hb, da, db, dz, he⟩ := paired_values L S (paired_identity hc) hA hB
  refine ⟨⟨⟨hF, ⟨⟨⟨hY, ⟨⟨hY, S.absDefined _⟩, ha⟩⟩, da⟩,
    ⟨⟨hY, ⟨⟨hY, S.absDefined _⟩, hb⟩⟩, db⟩⟩, ⟨⟨hY, S.absDefined _⟩, dz⟩⟩, hW⟩, ?_⟩
  rw [he]
  ring

theorem rubi01_04_01Rule044CombinePairedMagnitudes_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule044CombinePairedMagnitudes.heads rubi01_04_01Rule044CombinePairedMagnitudes .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule044CombinePairedMagnitudes.heads], fun E _ => ?_⟩
  exact rubi01_04_01Rule044CombinePairedMagnitudes_holds_of_laws (InterpretationLaws.realWithHeads E) (real_laws E)

example :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun k => if k = "p" then 1/2 else if k = "a1" ∨ k = "a2" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      rubi01_04_01Rule044CombinePairedMagnitudes.conditions ∧
    TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      rubi01_04_01Rule044CombinePairedMagnitudes.body := by
  norm_num [rubi01_04_01Rule044CombinePairedMagnitudes, rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting, crossTerm, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_04_01Rule044CombinePairedMagnitudes_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule044CombinePairedMagnitudes.heads rubi01_04_01Rule044CombinePairedMagnitudes .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule044CombinePairedMagnitudes.heads], fun E _ => ?_⟩
  exact rubi01_04_01Rule044CombinePairedMagnitudes_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_laws E)

example :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "p" then 1/2 else if k = "a1" ∨ k = "a2" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      rubi01_04_01Rule044CombinePairedMagnitudes.conditions ∧
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      rubi01_04_01Rule044CombinePairedMagnitudes.body := by
  norm_num [rubi01_04_01Rule044CombinePairedMagnitudes, rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting, crossTerm, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

/-- Only the two binomial magnitudes are combined; the surrounding function is unchanged. -/
def rubi01_04_01Rule045CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_04_01Rule045CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:75"
  shape := .antiderivRec; x := "x"
  body := rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (mul u factors) (.pow (add (base "c" "d" (.pow (v "x") (v "n"))) (mul (v "e") (.pow (v "x") (v "n2")))) (v "q")))]
  independent := rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)]
  priority := rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.priority
  description := "RUBI 1.1.3.4 #75: combine binomial magnitudes under an arbitrary weight"
  provenance := rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.provenance

/-- No special head meanings are needed for this variant. -/
def rubi01_04_01Rule045CombinePairedMagnitudes.heads : List HeadSemantics := []

private theorem rubi01_04_01Rule045CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_04_01Rule045CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule045CombinePairedMagnitudes, rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, factors, u, y, crossTerm, paired, base, product, phase, magnitude, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨hF, hY, hA⟩, -, hB⟩, hW⟩ := hF
  obtain ⟨ha, hb, da, db, dz, he⟩ := paired_values L S (paired_identity hc) hA hB
  refine ⟨⟨⟨hF, ⟨⟨⟨hY, ⟨⟨hY, S.absDefined _⟩, ha⟩⟩, da⟩,
    ⟨⟨hY, ⟨⟨hY, S.absDefined _⟩, hb⟩⟩, db⟩⟩, ⟨⟨hY, S.absDefined _⟩, dz⟩⟩, hW⟩, ?_⟩
  rw [he]
  ring

theorem rubi01_04_01Rule045CombinePairedMagnitudes_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule045CombinePairedMagnitudes.heads rubi01_04_01Rule045CombinePairedMagnitudes .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule045CombinePairedMagnitudes.heads], fun E _ => ?_⟩
  exact rubi01_04_01Rule045CombinePairedMagnitudes_holds_of_laws (InterpretationLaws.realWithHeads E) (real_laws E)

example :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun k => if k = "p" then 1/2 else if k = "a1" ∨ k = "a2" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      rubi01_04_01Rule045CombinePairedMagnitudes.conditions ∧
    TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      rubi01_04_01Rule045CombinePairedMagnitudes.body := by
  norm_num [rubi01_04_01Rule045CombinePairedMagnitudes, rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, crossTerm, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_04_01Rule045CombinePairedMagnitudes_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule045CombinePairedMagnitudes.heads rubi01_04_01Rule045CombinePairedMagnitudes .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule045CombinePairedMagnitudes.heads], fun E _ => ?_⟩
  exact rubi01_04_01Rule045CombinePairedMagnitudes_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_laws E)

example :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "p" then 1/2 else if k = "a1" ∨ k = "a2" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      rubi01_04_01Rule045CombinePairedMagnitudes.conditions ∧
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      rubi01_04_01Rule045CombinePairedMagnitudes.body := by
  norm_num [rubi01_04_01Rule045CombinePairedMagnitudes, rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, crossTerm, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
