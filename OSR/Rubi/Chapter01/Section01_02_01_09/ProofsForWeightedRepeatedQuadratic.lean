module

public import OSR.Rubi.Chapter01.Section01_02_01_09.ProofsPolynomialReductionsAtDoubleRoot
public import OSR.Rubi.Chapter01.Section01_02_01_09.ProofsPositiveOrderPolynomialReductionsAtDoubleRoot
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.RepeatedQuadraticOrderShift
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_09.ProofsPolynomialReductions
import OSR.Toolkit.PolynomialCoefficients

@[expose] public section

/-! # Raising the first order in a polynomial-weighted pair with a repeated root -/

namespace OSR.Rubi.WeightedRepeatedQuadratic

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
open OSR.Toolkit.CenteredPowerPrimitive (v z add mul x quad p c)
open OSR.Toolkit.AffineQuadraticResonance (quadraticValue)
open OSR.Toolkit.RepeatedQuadraticOrderShift (shiftedResult shiftedResidual weighted_reduction)

abbrev px := Expr.fn "Px" (.args [x])
abbrev fx := mul (v "f") (.pow x (z 2))
abbrev sx := mul (mul (z 2) (v "f")) x
abbrev second (even : Bool) := if even then add (v "d") fx else add (add (v "d") (mul (v "e") x)) fx
abbrev secondSlope (even : Bool) := if even then sx else add (v "e") sx
abbrev orderQ := v "q"
abbrev weight (even : Bool) := mul px (.pow (second even) orderQ)
abbrev source (even : Bool) := mul (mul px (.pow quad p)) (.pow (second even) orderQ)
abbrev coeff (k : ℤ) := Expr.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [px]) (.args [z k])
abbrev dpx := add (coeff 1) (mul (mul (z 2) (coeff 2)) x)
abbrev dweight (even : Bool) := add (mul dpx (.pow (second even) orderQ))
  (mul px (mul (mul orderQ (.pow (second even) (add orderQ (z (-1))))) (secondSlope even)))

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The same raising reduction for a full quadratic or an even quadratic as second factor. -/
theorem holds_of_laws (LP : PolynomialLawsNearPoint I P) (even : Bool) {cs : List Condition}
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hc : ∀ env : String → 𝕜, AllConditionsHold I P env cs →
      env "c" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" = 0 ∧ 2*env "p" + 1 ≠ 0)
    (hPoly : ∀ env : String → 𝕜, AllConditionsHold I P env cs →
      Heads.IsPolynomialFunction (⟨fun t => I.ext.fn "Px" [t], fun t => I.ext.fnDefined "Px" [t]⟩ : PartialFunction 𝕜) ∧
      2 = I.ext.bind Heads.polynomialDegree.sym [fun t => I.ext.fn "Px" [t]] []) :
    ReductionHoldsForAllExponents I P "x" cs (source even) (shiftedResult (weight even)) [("I1", shiftedResidual (dweight even))] := by
  let L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine weighted_reduction L (by cases even <;> decide) hc fun env hs t ht => ?_
  obtain ⟨hf, hdeg⟩ := hPoly env hs
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hval⟩ := coefficients_two LP hC hX hf (.inr hdeg)
  let ec := if even then 0 else env "e"
  let R := fun u => env "d" + ec*u + env "f"*u^2
  let R' := ec + 2*env "f"*t
  have hRval (u : 𝕜) : exprValue I P (Function.update env "x" u) (second even) = R u := by
    cases even <;> simp [second, exprValue, Function.update, R, ec]
  have hR'd : exprValue I P (Function.update env "x" t) (secondSlope even) = R' := by
    cases even <;> simp [secondSlope, exprValue, Function.update, R', ec]
  obtain ⟨⟨hFx, hQ⟩, hR⟩ := ht
  have hp : P.powDefined (quadraticValue (env "a") (env "b") (env "c") t) (env "p") := by
    simpa [quadraticValue, exprValue, Function.update] using hQ.2.2
  have hq : P.powDefined (R t) (env "q") := by
    simpa [hRval, exprValue, Function.update] using hR.2.2
  have hq' := L.pow.defined_add_neg_one hq
  have hqTerm : TermIsDefined I P (Function.update env "x" t) (.pow (second even) (add orderQ (z (-1)))) := by
    refine ⟨hR.1, ⟨trivial, trivial⟩, ?_⟩
    simpa [hRval, exprValue, Function.update] using hq'
  have dp : HasDerivAt (fun u => I.ext.fn "Px" [u]) (k1 + 2*k2*t) t :=
    (hasDerivAt_trinomial k0 k1 k2 t).congr_of_eventuallyEq (.of_forall hval)
  have dq : HasDerivAt (fun u => P.pow (R u) (env "q"))
      (env "q" * P.pow (R t) (env "q"-1) * R') t :=
    L.pow.hasDerivAt_comp hq (hasDerivAt_trinomial (env "d") ec (env "f") t)
  have hfAll : ∀ u, I.ext.fnDefined "Px" [u] := fun u => (hf.choose_spec u).1
  have hc1 : TermIsDefined I P (Function.update env "x" t) (coeff 1) := by
    simpa [coeff, px, TermIsDefined, Expr.closed, exprValue, DefinedWithPowers, evalWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, Function.update, Heads.polynomialCoefficient, DefinedSomewhere,
      eval, evalArguments, Defined, DefinedArguments, hfAll] using hk1.1
  have hc2 : TermIsDefined I P (Function.update env "x" t) (coeff 2) := by
    simpa [coeff, px, TermIsDefined, Expr.closed, exprValue, DefinedWithPowers, evalWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, Function.update, Heads.polynomialCoefficient, DefinedSomewhere,
      eval, evalArguments, Defined, DefinedArguments, hfAll] using hk2.1
  refine ⟨⟨hFx, hR⟩, ?_, hp, ?_, ?_⟩
  · exact ⟨⟨⟨hc1, ⟨⟨trivial, hc2⟩, trivial⟩⟩, hR⟩,
      ⟨hFx, ⟨trivial, hqTerm⟩, by cases even <;> trivial⟩⟩
  · simp [source, weight, quadraticValue, exprValue, Function.update, hRval]
    ring
  · have hk1v := hk1.2
    have hk2v := hk2.2
    dsimp [Heads.polynomialCoefficient] at hk1v hk2v
    simpa [weight, dweight, dpx, coeff, exprValue, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, eval, evalArguments, Function.update, hRval, hR'd, hk1v, hk2v, px, Heads.polynomialCoefficient, sub_eq_add_neg] using dp.fun_mul dq

abbrev discrTest : Condition := .eq OSR.Toolkit.AffineQuadraticResonance.discriminant (z 0)
abbrev degreeTest : Condition := .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [px]) (.args [])) (z 2)
abbrev polyTest : Condition := .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [px]) (.args [])
abbrev orderTest : Condition := .gt (z (-1)) p
abbrev degreeNonzero : Condition := .ne c (z 0)

local macro "read_condition" : tactic =>
  `(tactic| simp [ConditionHolds, TermIsDefined, exprValue, Expr.closed, Function.update,
    ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, DefinedSomewhere, DefinedSomewhereWithPowers,
    DefinedWithPowers, evalWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    evalBodies, polyTest, degreeTest, orderTest, degreeNonzero, discrTest,
    OSR.Toolkit.AffineQuadraticResonance.discriminant, Heads.isPolynomial, Heads.polynomialDegree] at *)

omit [CharZero 𝕜] in private theorem condition_of_mem (env : String → 𝕜) {C : Condition} :
    ∀ {cs : List Condition}, AllConditionsHold I P env cs → C ∈ cs → ConditionHolds I P env C
  | [], _, hm => by simp at hm
  | _ :: _, h, hm => (List.mem_cons.1 hm).elim (fun he => he ▸ h.1) (condition_of_mem env h.2)

omit [CharZero 𝕜] in
private theorem assumptions {cs : List Condition}
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hRate : ∀ q, I.lt q (-1) → 2*q + 1 ≠ 0)
    (h1 : polyTest ∈ cs) (h2 : degreeTest ∈ cs) (h3 : orderTest ∈ cs)
    (h4 : degreeNonzero ∈ cs) (h5 : discrTest ∈ cs)
    (env : String → 𝕜) (h : AllConditionsHold I P env cs) :
      (env "c" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" = 0 ∧ 2*env "p" + 1 ≠ 0) ∧
      (Heads.IsPolynomialFunction (⟨fun t => I.ext.fn "Px" [t], fun t => I.ext.fnDefined "Px" [t]⟩ : PartialFunction 𝕜) ∧
        2 = I.ext.bind Heads.polynomialDegree.sym [fun t => I.ext.fn "Px" [t]] []) := by
  have hh1 := condition_of_mem env h h1
  have hh2 := condition_of_mem env h h2
  have hh3 := condition_of_mem env h h3
  have hh4 := condition_of_mem env h h4
  have hh5 := condition_of_mem env h h5
  read_condition
  exact ⟨⟨hh4, by linear_combination hh5, hRate _ hh3⟩, (hP _ _).1 hh1.2, hh2.2.symm⟩

private theorem rate_real (q : ℝ) (hq : q < -1) : 2*q + 1 ≠ 0 := by
  linarith

private theorem rate_complex (q : ℂ) (hq : FieldInterpretation.complex.lt q (-1)) : 2*q + 1 ≠ 0 := by
  intro h
  have hm := congrArg Complex.re h
  have hq' := hq.2.2
  simp at hm hq'
  linarith

end OSR.Rubi.WeightedRepeatedQuadratic

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
open WeightedRepeatedQuadratic

/-- Raise the first quadratic order by integration by parts at a repeated root. -/
def rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic : CalculusRule :=
  { rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted with
    id := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.id ++ "AsPrintedAtRepeatedQuadratic"
    conditions := discrTest :: rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.conditions
    result := RepeatedQuadraticOrderShift.shiftedResult (weight false)
    integrals := [("I1", RepeatedQuadraticOrderShift.shiftedResidual (dweight false))] }

noncomputable def rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads : List HeadSemantics := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) (cs := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_real)
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) false hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) (cs := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_complex)
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) false hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

/-- Raise the first quadratic order by integration by parts at a repeated root. -/
def rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic : CalculusRule :=
  { rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrintedAtRepeatedQuadratic"
    conditions := discrTest :: rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions
    result := RepeatedQuadraticOrderShift.shiftedResult (weight true)
    integrals := [("I1", RepeatedQuadraticOrderShift.shiftedResidual (dweight true))] }

noncomputable def rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads : List HeadSemantics := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) (cs := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_real)
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) true hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) (cs := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_complex)
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) true hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

/-- Raise the first quadratic order by integration by parts at a repeated root. -/
def rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic : CalculusRule :=
  { rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted with
    id := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.id ++ "AsPrintedAtRepeatedQuadratic"
    conditions := discrTest :: rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.conditions
    result := RepeatedQuadraticOrderShift.shiftedResult (weight false)
    integrals := [("I1", RepeatedQuadraticOrderShift.shiftedResidual (dweight false))] }

noncomputable def rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads : List HeadSemantics := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) (cs := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_real)
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) false hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) (cs := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_complex)
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) false hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

/-- Raise the first quadratic order by integration by parts at a repeated root. -/
def rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic : CalculusRule :=
  { rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrintedAtRepeatedQuadratic"
    conditions := discrTest :: rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions
    result := RepeatedQuadraticOrderShift.shiftedResult (weight true)
    integrals := [("I1", RepeatedQuadraticOrderShift.shiftedResidual (dweight true))] }

noncomputable def rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads : List HeadSemantics := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) (cs := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_real)
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) true hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialDegree, Heads.polynomialCoefficient], fun E hE => by
    have hP := hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl
    have hh := assumptions (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) (cs := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic.conditions) hP (rate_complex)
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, polyTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeTest, px, Expr.args])
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, orderTest])
      (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeNonzero]) (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic])
    exact holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) true hC hX
      (fun env h => (hh env h).1) (fun env h => (hh env h).2)⟩

/-- On the distinct-root chart the ordinary reduction has exactly the printed result. -/
def rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots : CalculusRule :=
  { rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrinted with
    id := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.id ++ "AsPrintedAtDistinctQuadraticRoots"
    conditions := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.conditions }

noncomputable def rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots.heads : List HeadSemantics := rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots .real :=
  rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_real

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots .complex :=
  rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_complex

/-- On the distinct-root chart the ordinary reduction has exactly the printed result. -/
def rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots : CalculusRule :=
  { rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrintedAtDistinctQuadraticRoots"
    conditions := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.conditions }

noncomputable def rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots.heads : List HeadSemantics := rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots .real :=
  rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots .complex :=
  rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex

/-- On the distinct-root chart the ordinary reduction has exactly the printed result. -/
def rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots : CalculusRule :=
  { rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted with
    id := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.id ++ "AsPrintedAtDistinctQuadraticRoots"
    conditions := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.conditions }

noncomputable def rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots.heads : List HeadSemantics := rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots .real :=
  rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_real

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots .complex :=
  rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_complex

/-- On the distinct-root chart the ordinary reduction has exactly the printed result. -/
def rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots : CalculusRule :=
  { rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrintedAtDistinctQuadraticRoots"
    conditions := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.conditions }

noncomputable def rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots.heads : List HeadSemantics := rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots .real :=
  rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots .complex :=
  rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex

end OSR.Rubi
