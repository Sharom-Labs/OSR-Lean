module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules022To059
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
def rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers : CalculusRule := { rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting with
  id := "integration.rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:5"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))] }

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers_holds_real :
    rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.conditions rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.body rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.result rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.integrals
  intro env hcs t hF
  simp [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers, rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [PowerDerivativeLaws.real.pow_two] at *
  have hrel := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : ℝ) : a * c + b * d * PowerExtension.real.pow x 4 = (a + b * x ^ 2) * (c + d * x ^ 2) := by
    rw [show PowerExtension.real.pow x 4 = x ^ 4 by exact_mod_cast PowerDerivativeLaws.real.pow_int x 4]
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
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers_instance_real :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" then 0 else if k = "p" then 1/2 else 1
    (∀ c ∈ rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers.body := by
  norm_num [rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewritingWithDefinedSourcePowers, rubi01_01_02_03Rule005TwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

/-- The factor rewrite on its real power domain. -/
def rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale : CalculusRule := { rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:20"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0))] }

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale_holds_real :
    rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.HoldsForAllExponents .real := by
  let L := InterpretationLawsNearPoint.real
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  change ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.conditions rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.body rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.result rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.integrals
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale, rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "p" = m, env "c" = c, env "d" = d, env "n" = j,
      env "q" = n at *
  obtain ⟨hbal, hd, hScale⟩ := hc
  obtain ⟨⟨hX, hA⟩, _, hC⟩ := hF
  generalize P.pow x j = X at *
  have hFactor : a + b * X = (b * d⁻¹) * (c + d * X) := by
    field_simp
    linear_combination -hbal
  have hScale' : (∃ k : ℤ, m = k) ∨ I.lt 0 (b * d⁻¹) := by
    simpa [I, FieldInterpretation.real, intValue?_eq_some_iff, L.pow.pow_neg_one, hd] using hScale
  have hA' : P.powDefined ((b * d⁻¹) * (c + d * X)) m := hFactor ▸ hA
  have H := L.scale _ _ _ hScale' hA'
  obtain ⟨hmn, hValue⟩ := rpow_add_of_defined H.2.1 hC
  have hAValue : P.pow (a + b * X) m = P.pow (b * d⁻¹) m * P.pow (c + d * X) m := hFactor.symm ▸ H.2.2
  have hValue' : P.pow (c + d * X) (m + n) = P.pow (c + d * X) m * P.pow (c + d * X) n := hValue
  exact ⟨⟨hX, hmn⟩, ⟨hd, H.1⟩, by rw [hValue', hAValue]; ring⟩

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale_instance_real :
    let env : String → ℝ := fun k => if k = "p" then 1/3 else if k = "q" ∨ k = "n" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale.body := by
  norm_num [rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingWithDefinedScale, rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_neg_one]

/-- The scale is still defined when the binomial's quadratic coefficient vanishes. -/
def rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial : CalculusRule := { rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting with
  id := "integration.rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:70"
  offCutComplex := []
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "a"))),
    .ne (.var "a") (.int 0)] }

noncomputable def rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.heads : List HeadSemantics := rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting.heads

theorem rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.conditions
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

theorem rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.conditions G rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.result rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_integrand_splits L)

theorem rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_holds_real : rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.heads, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting.heads], fun E _ =>
    rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

theorem rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "b" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial.body := by
  norm_num [rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewritingWithPossiblyConstantBinomial, rubi01_01_02_03Rule059TwoQuadraticBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]

end OSR.Rubi
