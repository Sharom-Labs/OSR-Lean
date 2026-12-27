module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArbitraryFunctions
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! The coefficients in the rule with constant `v` and an arbitrary factor `u(x)` need not be proportional. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The extra denominator power must have a value; proportionality is unnecessary for constant bases. -/
def rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases : CalculusRule :=
  { rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting with
    id := "integration.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases"
    conditions := [.defined (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "m"))]
    body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n"))
    integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))]
    independent := ["a", "b", "v", "m", "c", "d", "n"]
    description := "Rewriting with two independent constant bases" }

private theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.conditions (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
      rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.result [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases, rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hF ⊢
  simp only [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases, AllConditionsHold, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ConditionHolds, TermIsDefined, exprValue] at hc
  read_rule at hc

  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have h3 := hc
  have p1 := L.alg.add (c + d * v) m n h3 h2
  have h4 := L.pow_ne h3
  refine ⟨p1.1, ⟨h1, h3, h4⟩, ?_⟩
  rw [p1.2]
  generalize P.pow (a + b * v) m = X
  generalize P.pow (c + d * v) m = Y at *
  generalize P.pow (c + d * v) n = Z
  field_simp

def rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.heads : List HeadSemantics := []

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.heads rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u"]) (F := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))]) (by decide) (by decide) {} fun E =>
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases.heads rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases .complex :=
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u"]) (F := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))]) (by decide) (by decide) {} fun E =>
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)

private def constantBasesSample : String → ℝ
  | "b" | "m" => 2
  | "c" | "n" => 3
  | "d" => 4
  | _ => 1

private theorem independent_constant_bases_applies_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ args => args.headD 0
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := constantBasesSample
    let r := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      (∀ x, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
      evalWithPowers I P (Function.update env "x" 1) r.body ≠
        evalWithPowers I P (Function.update env "x" 2) r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.conditions[0]! := by
  dsimp only
  simp only [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingIndependentConstantBases, rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [constantBasesSample, PowerExtension.realWithHeads, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, Real.rpow_natCast]

end OSR.Rubi
