module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_12.StatedRule014
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationSums

@[expose] public section
noncomputable section

/-! # Even and odd polynomial parts at arbitrary source orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
/-- The even-odd expansion uses only the unit shift of the source power and a defined polynomial degree. -/
def rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder : CalculusRule := { rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion with
  id := "integration.rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:16"
  conditions := [.defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))] }

noncomputable def rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads : List HeadSemantics :=
  [Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.finiteSum]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.conditions rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.body rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.result rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder, rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hm, -⟩, h4⟩ := hF
  have hf := ((hX.2 _ _).1 hc.2).1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨hm, ⟨⟨hc, h2⟩, r0⟩⟩, h4⟩, ⟨p1.1, ⟨⟨hc, h2⟩, r1⟩⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → P.pow x m * S * P.pow (a + b * x ^ 2) p + P.pow x (m + 1) * T
      * P.pow (a + b * x ^ 2) p = P.pow x m * Y * P.pow (a + b * x ^ 2) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    ring
  exact key _ _ _ r2

theorem rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads]) _ rfl)⟩

theorem rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.heads]) _ rfl)⟩

theorem rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True,
      bindDefined := fun _ _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "m" then 1/2 else if k = "b" then 0 else 1
    (∀ c ∈ rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.body := by
  norm_num [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder, rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers, DefinedSomewhere,
    evalBodiesAsFunctionsWithPowers, Defined, DefinedArguments, evalArguments, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True,
      bindDefined := fun _ _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "m" then 1/2 else if k = "b" then 0 else 1
    (∀ c ∈ rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder.body := by
  norm_num [rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansionAtAnyOrder, rubi01_01_02_12Rule014XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers, DefinedSomewhere,
    evalBodiesAsFunctionsWithPowers, Defined, DefinedArguments, evalArguments, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end OSR.Rubi
