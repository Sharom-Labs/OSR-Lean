module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_06.ProofsRules010To071OfBinomialPowerAndExpOfArccotByRewriting
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.RetainedComplexCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Only the new power of `x` has integral order; retain the cut for the new binomial. -/
def rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
    id := "integration.rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder"
    offCutComplex := rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex.drop 1
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions }

def rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

theorem rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder.heads rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder.heads])
    (fun E => branchCutsAreThin_of_subset (fun _ hm => List.mem_cons_of_mem _ hm)
      (fun _ h _ hm => h _ (List.mem_cons_of_mem _ hm)) (rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting_branch_cuts_thin_complex E)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingAtIntegralDoubleOrder, rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting, List.drop, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsz⟩ := ht
  obtain ⟨⟨j, hj⟩, hd⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "a" ^ 2 * t ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "a" ^ 2 * v ^ 2) (hasDerivAt_const_add_mul_sq _ _ _) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : (PowerExtension.complexWithHeads E).powDefined t (2 * env "p") :=
    .inr ⟨t0, j, hj⟩
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "a" ^ 2 * t ^ 2) q := fun q => .inl hsz
  have X0 := L.pow_ne dX
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow v (2 * env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "a" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ dX hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hd hj; simp [-mul_inv_rev, -one_mul, *]
  · clear hd hj; simp [-mul_inv_rev, -one_mul, *]
  · exact mul_ratio_cancel X0 Z0

/-- Only the new power of `x` has integral order; retain the cut for the new binomial. -/
def rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting with
    id := "integration.rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder"
    offCutComplex := rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.offCutComplex.drop 1
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.conditions }

def rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

theorem rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder.heads rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder.heads])
    (fun E => branchCutsAreThin_of_subset (fun _ hm => List.mem_cons_of_mem _ hm)
      (fun _ h _ hm => h _ (List.mem_cons_of_mem _ hm)) (rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex E)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingAtIntegralDoubleOrder, rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting, List.drop, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hA⟩, hsz⟩ := ht
  obtain ⟨⟨j, hj⟩, hd⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp
      ring)
  have dX : (PowerExtension.complexWithHeads E).powDefined t (2 * env "p") :=
    .inr ⟨t0, j, hj⟩
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne dX
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v ^ 2) (env "p") * ((PowerExtension.complexWithHeads E).pow v (2 * env "p") * ((PowerExtension.complexWithHeads E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_mul_pow_eq_zero sX sU sZ dX hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hd hj; simp [-mul_inv_rev, -one_mul, *]
  · clear hd hj; simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_mul_cancel X0 Z0

end OSR.Rubi
