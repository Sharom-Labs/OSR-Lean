module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting
import OSR.Toolkit.IntegralScaledFactor
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Integral powers of scaled polynomial and generalized polynomial bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order this scaled power does not need a branch cut. -/
def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "q") :: rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics :=
  rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder_holds_complex :
    rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "q") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_integrand_splits L env hc.2)


theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder_instance :
    IntegralScaleInstance rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.offCutComplex.head! "logPolynomial" 2 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_scale_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]
  · have hz : ∀ᶠ t : ℂ in 𝓝 2, -1 + t ^ 2 ≠ 0 :=
      (show Continuous fun t : ℂ => -1 + t ^ 2 by fun_prop).continuousAt.eventually_ne (by norm_num)
    filter_upwards [isOpen_ne.mem_nhds (show (2 : ℂ) ≠ 0 by norm_num), hz] with t h0 hz
    integral_scale_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]
    exact ⟨⟨.inr ⟨h0, 3, by norm_num⟩, .inr ⟨hz, 3, by norm_num⟩⟩, .inr ⟨h0, 2, by norm_num⟩, h0⟩
  · integral_scale_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]

/-- The normalization also works when the quadratic coefficient is zero. -/
def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic : CalculusRule :=
  { rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic"
    legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:14"
    conditions := [.int (.fn "k" (.args [(.var "q")])),
    .int (.fn "k" (.args [(.var "q")])),
    .or (.int (.var "q")) (.defined (.app1 .ln (.var "d"))),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.heads : List HeadSemantics := []

private theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.conditions
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d") := by
  intro env hcs c1 c0 y hu
  read_values at c1 c0 hu ⊢
  split_bases L

private theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.body G (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.conditions G rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.result rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "q") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_integrand_splits L)

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.heads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.heads], fun E _ =>
    rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

def quadraticScaleSample (s : String) : ℝ :=
  if s = "q" then 1/2 else if s = "e" ∨ s = "n" then 0 else 1

def quadraticScaleSampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation quadraticScaleSampleHeads
    let P := PowerExtension.realWithHeads quadraticScaleSampleHeads
    (∀ c ∈ rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.conditions, ConditionHoldsWithPowers I P quadraticScaleSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update quadraticScaleSample "x" x) rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic.body := by
  have hz : intValue? (0 : ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · norm_num [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic, quadraticScaleSample, quadraticScaleSampleHeads, ConditionHoldsWithPowers,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, hz]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv
    norm_num [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithPossiblyConstantQuadratic, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, quadraticScaleSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
      Real.rpow_zero, hv]

end OSR.Rubi
