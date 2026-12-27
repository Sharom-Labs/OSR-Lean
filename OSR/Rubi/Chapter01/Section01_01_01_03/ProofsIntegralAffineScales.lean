module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.AffineScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules075To080AndVersion4_16Rules063To068OfThreeLinearPowersByRewriting
import OSR.Toolkit.IntegralScaledFactor
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Integral powers of scaled affine bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.heads

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_holds_off_all_cuts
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
    (fun env hc => rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting_integrand_splits L env hc.2)

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_03Rule077ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_01_03Rule077ThreeLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_03Rule077ThreeLinearPowersRewriting.heads

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_03Rule077ThreeLinearPowersRewriting_holds_off_all_cuts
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
    (fun env hc => rubi01_01_01_03Rule077ThreeLinearPowersRewriting_integrand_splits L env hc.2) (by decide) ?_
  intro env hc c1 c0
  have hcs := hc.2
  read_values at c1 c0 ⊢
  split_bases L

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_03Rule079ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_01_01_03Rule079ThreeLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_03Rule079ThreeLinearPowersRewriting.heads

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_03Rule079ThreeLinearPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers_with_inverse_scale (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_01_01_03Rule079ThreeLinearPowersRewriting_integrand_splits L env hc.2) (by decide) ?_
  intro env hc c1 c0
  have hcs := hc.2
  read_values at c1 c0 ⊢
  split_bases L

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_03Rule080ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_01_03Rule080ThreeLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_03Rule080ThreeLinearPowersRewriting.heads

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_03Rule080ThreeLinearPowersRewriting_holds_off_all_cuts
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
    (fun env hc => rubi01_01_01_03Rule080ThreeLinearPowersRewriting_integrand_splits L env hc.2) (by decide) ?_
  intro env hc c1 c0
  have hcs := hc.2
  read_values at c1 c0 ⊢
  split_bases L

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.heads

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers_with_inverse_scale (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
      (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))))
      (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1))))
      (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting_integrand_splits L env hc.2) (by decide) ?_
  intro env hc c1 c0
  have hcs := hc.2
  read_values at c1 c0 ⊢
  split_bases L

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder"
    conditions := .int (.var "n") :: rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.heads

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder_holds_complex :
    rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_holds_off_all_cuts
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
    (fun env hc => rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting_integrand_splits L env hc.2) (by decide) ?_
  intro env hc c1 c0
  have hcs := hc.2
  read_values at c1 c0 ⊢
  split_bases L

theorem rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting.offCutComplex.head! "c" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_03Rule075XPowerTimesTwoLinearPowersRewriting]

theorem rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder rubi01_01_01_03Rule077ThreeLinearPowersRewriting.offCutComplex.head! "a" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_03Rule077ThreeLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_03Rule077ThreeLinearPowersRewriting]

theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder rubi01_01_01_03Rule079ThreeLinearPowersRewriting.offCutComplex.head! "a" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_03Rule079ThreeLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_03Rule079ThreeLinearPowersRewriting]

theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder rubi01_01_01_03Rule080ThreeLinearPowersRewriting.offCutComplex.head! "a" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_03Rule080ThreeLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_03Rule080ThreeLinearPowersRewriting]

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.offCutComplex.head! "a" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting]

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.offCutComplex.head! "a" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingIntegralAffineOrder, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting]

end OSR.Rubi
