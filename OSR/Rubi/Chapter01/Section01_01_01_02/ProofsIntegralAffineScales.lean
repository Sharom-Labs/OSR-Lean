module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.AffineScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules046To050AndVersion4_16Rule032ByRewriting
import OSR.Toolkit.IntegralScaledFactor
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Integral powers of scaled affine bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting with
    id := "integration.rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.heads

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_holds_off_all_cuts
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
    (fun env hc => rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting_integrand_splits L env hc.2)

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting with
    id := "integration.rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "m") :: rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.var "b") (.var "x"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))
        (.pow (.var "c") (.int (-1))))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1))))
      (.var "m") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting_integrand_splits L env hc.2)

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting with
    id := "integration.rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.heads

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers_with_inverse_scale (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting_integrand_splits L env hc.2) (by decide) ?_
  intro env hc c1 c0
  have hcs := hc.2
  read_values at c1 c0 ⊢
  split_bases L

theorem rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting.offCutComplex.head! "c" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_02Rule046XPowerTimesLinearPowerRewritingIntegralAffineOrder, rubi01_01_01_02Rule046XPowerTimesLinearPowerRewriting]

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.offCutComplex.head! "" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingIntegralAffineOrder, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting]

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting.offCutComplex.head! "a" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting]

end OSR.Rubi
