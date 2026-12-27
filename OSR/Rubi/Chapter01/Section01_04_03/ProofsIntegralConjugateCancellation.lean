module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Cancel the conjugate binomial at an integral order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order the printed quotient cancels wherever it is defined. -/
theorem conjugate_binomial_zpow_cancel {u v : ℂ} (hv : v ≠ 0) (q : ℤ) :
    v ^ (-q) * ((u * v) ^ (-q))⁻¹ = u ^ q := by
  rw [mul_zpow, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hv), one_mul, zpow_neg, inv_inv]

/-- Cancel the conjugate binomial before forming the residual integral.
The resulting formula works for every `q` in the source domain.
This also covers zeros of the cancelled binomial when the source is defined. -/
def rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation : CalculusRule :=
  { rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation"
    offCutComplex := [.var "x"]
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.pow (.var "x") (.var "m"))
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p")))]
    conditions := [] }

noncomputable def rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation.heads : List HeadSemantics := []

theorem rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation.heads rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation.heads]) (fun _ => branchCutsAreThin_of_moves (by decide)) (.inl rfl) fun E => ?_
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives
    (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ [(.var "x", .var "m")] (by simp))
    _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation] at hF hz ⊢
  slope_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting] at hF hz ⊢
  have hn := L.pow_ne hz
  have hx := L.pow.ne_zero _ _ hz
  have he := left_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.1)
  refine ⟨by tauto, by tauto, by ring, ?_⟩
  field_simp

theorem rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation_instance :
    IntegralCutPointInstance rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting.offCutComplex[1]! integralXEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewritingIntegralConjugateCancellation, rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting]

end OSR.Rubi
