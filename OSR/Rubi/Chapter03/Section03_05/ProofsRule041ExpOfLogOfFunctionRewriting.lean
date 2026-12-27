module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
public import OSR.Toolkit.BasePowers

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 3.5 #41 where the new integrand has a value. -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined : CalculusRule := {rubi03_05Rule041ExpOfLogOfFunctionRewriting with
  id := rubi03_05Rule041ExpOfLogOfFunctionRewriting.id ++ "WhereDefined"
  conditions := [.defined (variableToThePowerATimesLogarithm "u" "f")]}

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (X : PowEqExpMulLnLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.conditions rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.body rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.result
        rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined, rubi03_05Rule041ExpOfLogOfFunctionRewriting, variableToThePowerATimesLogarithm, aTimesLogarithmOfVariable,
      variableExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "f" = f, env "u" = u at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.intro hc hF
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [X _ _ h1, X _ _ h3]
  congr 1; ring

def rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads : List HeadSemantics := []

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads], fun E _ =>
    rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_of_laws (.realWithHeads E) fun u q h => by
      change u ^ q = Real.exp (q * Real.log u)
      rw [Real.rpow_def_of_pos h, mul_comm]⟩

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads], fun E _ =>
    rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_of_laws (.complexWithHeads E) fun u q h => by
      change u ^ q = Complex.exp (q * Complex.log u)
      rw [Complex.cpow_def_of_ne_zero h, mul_comm]⟩

open OSR.Calculus in
/-- `rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.withConstantsOffCut with id := "integration.rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut" }

/-- The heads of `rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut`. -/
noncomputable def rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefinedWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined.heads]) rubi03_05Rule041ExpOfLogOfFunctionRewritingWhereDefined_holds_off_all_cuts

end OSR.Rubi
