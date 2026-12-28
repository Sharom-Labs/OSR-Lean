module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic

@[expose] public noncomputable section

/-! # Combining real binomial powers on their source domains -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Only the balance cancelling the mixed term is required. -/
def rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers : CalculusRule := { rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting with
  id := "integration.rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))] }

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers_holds_real :
    rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.conditions rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.body rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.result rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.integrals
  intro env hcs t hF
  simp [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers, rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [PowerDerivativeLaws.real.pow_two] at *
  have e4 (x : ℝ) : PowerExtension.real.pow x 4 = x ^ 4 := by exact_mod_cast PowerDerivativeLaws.real.pow_int x 4
  simp only [e4] at *
  have hrel := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hs (x : ℝ) : a * c + b * d * x ^ 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    linear_combination -x ^ 2 * hrel
  have hp (x : ℝ) : ∀ (hA : PowerExtension.real.powDefined (a + b * x ^ 2) p)
      (hC : PowerExtension.real.powDefined (c + d * x ^ 2) p),
      PowerExtension.real.powDefined ((a + b * x ^ 2) * (c + d * x ^ 2)) p ∧
      PowerExtension.real.pow ((a + b * x ^ 2) * (c + d * x ^ 2)) p =
        PowerExtension.real.pow (a + b * x ^ 2) p * PowerExtension.real.pow (c + d * x ^ 2) p := by
    intro hA hC
    by_cases h : ∃ j : ℤ, p = j
    · obtain ⟨j, rfl⟩ := h
      refine real_mul_pow_of_opposite_linears a c b d (x ^ 2) j ?_ ?_ (by linear_combination hrel) hA hC <;>
        exact .inl ⟨j, (intValue?_eq_some_iff _ _).2 rfl⟩
    · have h1 := hA.resolve_right fun H => h H.2
      have h2 := hC.resolve_right fun H => h H.2
      exact ⟨.inl (mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩
  simp only [hs]
  refine ⟨⟨hX, (hA.and hC).mono fun x h => (hp x h.1 h.2).1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" then 0 else if k = "p" then 1/2 else 1
    (∀ c ∈ rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.body := by
  norm_num [rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers, rubi01_01_02_04Rule001XPowerTimesTwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- The scale is still defined when the binomial's quadratic coefficient vanishes. -/
def rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial : CalculusRule := { rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting with
  id := "integration.rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:85"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "a"))),
    .ne (.var "a") (.int 0)] }

noncomputable def rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.heads : List HeadSemantics := rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.conditions
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.conditions G rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.result rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_integrand_splits L)

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_holds_real : rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.heads, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "b" then 0 else 1
    (∀ c ∈ rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.body := by
  norm_num [rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial, rubi01_01_02_04Rule067XPowerTimesTwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

end OSR.Rubi
