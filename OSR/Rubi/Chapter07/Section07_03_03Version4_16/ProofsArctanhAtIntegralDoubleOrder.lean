module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules037To054WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_03Version4_16.ProofsLocallyConstantFactor
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.RetainedComplexCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Only the new power of `x` has integral order; retain the cut for the new binomial. -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder"
    offCutComplex := rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.offCutComplex.drop 1
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions }

def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder.heads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder .complex := by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder.heads])
    (fun E => branchCutsAreThin_of_subset (fun _ hm => List.mem_cons_of_mem _ hm)
      (fun _ h _ hm => h _ (List.mem_cons_of_mem _ hm)) (rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_branch_cuts_thin_complex E)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder, rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, List.drop, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨q0, hU⟩, hA⟩, hsz⟩ := ht
  obtain ⟨⟨j, hj⟩, -, -, dz⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have he (v : ℂ) : env "c" * v ^ 2 * (env "d")⁻¹ = (env "c" * (env "d")⁻¹) * v ^ 2 := by ring
  simp only [he] at hsz ⊢

  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + (env "c" * (env "d")⁻¹) * t ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + (env "c" * (env "d")⁻¹) * v ^ 2) (hasDerivAt_const_add_mul_sq _ _ _) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dX : (PowerExtension.complexWithHeads E).powDefined t (2 * env "p") :=
    .inr ⟨t0, j, hj⟩
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + (env "c" * (env "d")⁻¹) * t ^ 2) q := fun q => .inl hsz
  have X0 := L.pow_ne dX
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow v (2 * env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + (env "c" * (env "d")⁻¹) * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ dX hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hj; simp [-mul_inv_rev, -one_mul, *]
  · clear hj; simp [-mul_inv_rev, -one_mul, *]
  · exact mul_ratio_cancel X0 Z0

/-- The integral coordinate power case permits an arbitrary factor `u(x)`. -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorAtIntegralDoubleOrder : CalculusRule :=
  { rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor with
    id := "integration.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorAtIntegralDoubleOrder"
    offCutComplex := rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder.offCutComplex
    conditions := rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder.conditions }

def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorAtIntegralDoubleOrder.heads : List HeadSemantics := []

theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorAtIntegralDoubleOrder_holds_complex :
    rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingAtIntegralDoubleOrder_holds_off_all_cuts

end OSR.Rubi
