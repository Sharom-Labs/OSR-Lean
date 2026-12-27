module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Integral orders in a pair of reciprocal arctangent factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral orders the factorization holds even when one factor is negative real. -/
def rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder : CalculusRule :=
  { rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
    id := "integration.rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder"
    conditions := [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions[0]!, .int (.var "p"), .ne (.var "a") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder.heads : List HeadSemantics := rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads

set_option linter.unusedSimpArgs false in
theorem rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder.heads rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder.heads, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, AllHeadsHaveMeaning, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder.heads) (by simp [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder.heads, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting, List.getElem!_cons_zero] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, hA⟩ := ht
  obtain ⟨hd, ⟨k, hk⟩, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have cEq : env "c" = env "a" ^ 2 * env "d" := by linear_combination hd
  have un := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := by
    intro hc
    have hd0 := (mul_eq_zero.mp (hc ▸ cEq.symm)).resolve_left (pow_ne_zero 2 a0)
    simp [hc, hd0] at un
  let w := (env "a" * t)⁻¹
  have heq : env "c" * ((1 + -(Complex.I * w)) * (1 + Complex.I * w)) =
      env "c" + env "d" * (t ^ 2)⁻¹ := by
    have hprod : (1 + -(Complex.I * w)) * (1 + Complex.I * w) = 1 + w^2 := by
      linear_combination -w^2 * Complex.I_sq
    rw [hprod, cEq]
    dsimp only [w]
    field_simp
  have hl := left_ne_zero_of_mul (right_ne_zero_of_mul (heq.symm ▸ un))
  have hr := right_ne_zero_of_mul (right_ne_zero_of_mul (heq.symm ▸ un))
  have eA : 1 + -1 * Complex.I * (env "a" * t)⁻¹ = 1 + -(Complex.I * w) := by dsimp [w]; ring
  simp only [hi, eA]
  refine ⟨fun _ => 0, fun _ => (PowerExtension.complexWithHeads E).pow (env "c") (env "p"), 0,
    fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, hu, hi', a0, t0, hA, hk, L.pow.int_defined _ _ hl, L.pow.int_defined _ _ hr, ← show w = _ from rfl]
    exact L.pow.int_defined _ _ hr
  · simp [hk, L.pow.int_defined _ _ c0]
  · rw [hk, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← heq, mul_zpow, mul_zpow]
    ring

private theorem reciprocal_factor_sample_sq : (Complex.I / 2) ^ 2 = -(1 / 4 : ℂ) := by
  rw [div_pow, Complex.I_sq]; ring

theorem rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder_instance :
    IntegralCutPointInstance rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex[0]! integralXEnv (Complex.I / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
  · let t := Complex.I / 2
    have ht : t ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
    have hc : ContinuousAt (fun x : ℂ => 1 + x^2) t := continuousAt_const.add (continuousAt_id.pow 2)
    have hmem : 1 + t^2 ∈ Complex.slitPlane := by
      rw [show t^2 = -(1 / 4 : ℂ) from reciprocal_factor_sample_sq]
      norm_num [Complex.mem_slitPlane_iff]
    filter_upwards [continuousAt_id.eventually_ne ht, hc.eventually (Complex.isOpen_slitPlane.mem_nhds hmem)] with x hx hxA
    have hs : x^2 ≠ 0 := pow_ne_zero 2 hx
    have hb : 1 + (x^2)⁻¹ ≠ 0 := by
      intro h
      have eq := congrArg (fun z : ℂ => z * x^2) h
      simp only [add_mul, one_mul, inv_mul_cancel₀ hs, zero_mul] at eq
      exact Complex.slitPlane_ne_zero hxA (by linear_combination eq)
    integral_cut_point_values [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
    have hpi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    simp only [id_eq] at hx
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hxA
    tauto
  · integral_cut_point_values [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralOrder, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
    rw [mul_pow, Complex.I_sq]; norm_num

end OSR.Rubi
