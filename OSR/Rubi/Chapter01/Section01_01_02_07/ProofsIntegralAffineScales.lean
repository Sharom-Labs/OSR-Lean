module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules024To048
public import OSR.Toolkit.AffineScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRule024LinearPowerTimesQuadraticBinomialPowerRewriting
import OSR.Toolkit.IntegralScaledFactor

@[expose] public section
noncomputable section

/-! # Integral powers of scaled affine bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1)))))
      (.var "c")
      (.var "n") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits L env hc.2)


theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder
      rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex.head! "c" := by
  refine ⟨?_, ?_, ?_⟩
  · affine_scale_values [rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder,
      rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting]
  · let e : Expr := .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "w"))
    have ha : AnalyticPowerExpression "x" e := by analytic_power_expression
    have hd : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads)
        (PowerExtension.complexWithHeads reciprocalCutHeads) (Function.update (affineScaleEnv "c") "x" 2) e := by
      norm_num [e, affineScaleEnv, DefinedWithPowers, evalWithPowers, Function.update,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
        Complex.mem_slitPlane_iff]
    apply (ha.local_complex (affineScaleEnv "c") 2 hd).2.mono
    intro t ht
    simp [e, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder,
      rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, affineScaleEnv, reciprocalCutHeads,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, Function.update] at ht ⊢
    refine ⟨ht.1, .inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by omega⟩, ht.2⟩
  · affine_scale_values [rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder,
      rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting]

end OSR.Rubi
