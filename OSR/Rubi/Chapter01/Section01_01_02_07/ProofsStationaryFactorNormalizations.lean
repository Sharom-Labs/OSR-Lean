module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule027
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules024To048
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules027To047
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public noncomputable section

/-! # Factoring with possibly constant factors

Normalizing a real affine factor does not need a nonzero slope. Factoring
the quadratic at an integer order does not need a nonzero quadratic
coefficient, and its linear weight can have any order. For a noninteger
quadratic order the same split works with a positive constant scale.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The written factorization, including constant factors. -/
def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase : CalculusRule := { rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:33"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.defined (.app1 .ln (.var "c"))),
    .ne (.var "c") (.int 0)] }

/-- The original head list. -/
def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.heads : List HeadSemantics := rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.conditions G rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.result rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase_integrand_splits L)

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase_holds_real : rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.heads, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
    rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase.body := by
  norm_num [rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPossiblyConstantAffineBase, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- The written factorization, including constant factors. -/
def rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots : CalculusRule := { rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients with
  id := "integration.rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:36"
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .ne (.var "a") (.int 0),
    .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))] }

/-- The original head list. -/
def rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.heads : List HeadSemantics := rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads

private theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.conditions rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.body rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.result rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hScale, ha, ⟨-, hRoot⟩⟩ := hc
  obtain ⟨hL, hQ⟩ := hF
  let r := I.root (-1 * b * a⁻¹) 2
  have hq : a * r ^ 2 = -b := by
    dsimp [r]
    rw [L.root_sq _ hRoot]
    field_simp
  have hFact : a + b * x ^ 2 = a * ((1 + -1 * r * x) * (1 + r * x)) := by
    linear_combination x ^ 2 * hq
  have hScaled := L.scale a ((1 + -1 * r * x) * (1 + r * x)) p hScale (hFact ▸ hQ)
  have h1 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have hSplit := L.conj (1 + -1 * r * x) (1 + r * x) 1 1 p
    (hScale.imp id fun _ => ⟨h1, h1⟩) (by ring)
  obtain ⟨hD, hE⟩ := hSplit.1.mp hScaled.2.1
  exact ⟨⟨⟨hL, ⟨ha, hRoot⟩, hD⟩, ⟨ha, hRoot⟩, hE⟩, hScaled.1, by
    change P.pow a p * (P.pow (c + d * x) n * P.pow (1 + -1 * r * x) p * P.pow (1 + r * x) p) = _
    rw [hFact, hScaled.2.2, hSplit.2 hScaled.2.1]
    ring⟩

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_holds_real : rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.heads, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_holds_complex :
    rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("b", [([], 4)]), ("d", [([], 2)]), ("x", [([], -2)])]
    ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.heads, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads],
      fun E _ => rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩
    (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "n" ∨ k = "p" then 1/2 else 1
    (∀ c ∈ rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.body := by
  norm_num [rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "n" ∨ k = "p" then 1/2 else 1
    (∀ c ∈ rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots.body := by
  norm_num [rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedQuadraticRoots, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

open OSR.FractionalPower.RealCounterexample

/-- At unit coefficients, `n = 1`, `p = -1`, the source is positive near one, but the residual takes the real square root of `-1`. This is a refutation of the translated statement without `NiceSqrtQ`. -/
theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_real :
    ¬ rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting
  let env : String → ℝ := fun k => if k = "p" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ r.integrals[0]! ?_ ?_
  · real_defined [r, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting, env, intValue?_eq_some_iff]
  · filter_upwards [real_bases_near_one 1, real_bases_near_one 2] with v ⟨_, hA, _⟩ ⟨_, hQ, _⟩
    simp only [pow_one] at hA
    real_defined [r, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting, env, Function.update, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, intValue?_eq_some_iff, hA, hQ]
  · simp [r, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting]
  · real_defined [r, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewriting, env, Function.update, intValue?_eq_some_iff]

end OSR.Rubi
