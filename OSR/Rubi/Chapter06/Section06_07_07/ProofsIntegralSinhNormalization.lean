module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.IntegralNormalizedSquares
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Cut-free square normalization at integral extracted orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral extracted orders the square normalization needs no slit tests. -/
def rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting with
    id := "integration.rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.var "f") (.var "g")) (.int 0)] }

noncomputable def rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder.heads rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <| by
  refine ⟨by simp [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder.heads, rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hn, hg⟩ := hc
  obtain rfl : g = -f := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 + 1 := by
    rw [L.fn.cosh_exp, L.fn.sinh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have hz := L.squared_normalization_defined_of_int hn hF2 (a := -2 * f) (w := I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹)) (by rw [c]; ring)
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  refine ⟨⟨hF1, L.sinh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.sinh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 : f ≠ 0 := by
      rintro rfl
      exact u0 (by ring)
    rw [show f + -f * (2 * S ^ 2 + 1) = -2 * f * S ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹)) (2 * n) = X1 at *
    field_simp

noncomputable def integralSinhNormalizationSample (s : String) : ℂ :=
  if s = "d" then -2 else if s = "g" then -1 else 1

theorem rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting.offCutComplex.head! integralSinhNormalizationSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewritingIntegralNormalizedOrder, rubi06_07_07Rule030ExpTimesPowerOfLinearInCoshRewriting]
  all_goals norm_num [integralSinhNormalizationSample, intValue?_eq_some_iff, -Filter.eventually_and]
  all_goals try exact ⟨2, by norm_num⟩
  · have hn : (1 : ℂ) + -Complex.cosh (-2) ≠ 0 := by
      rw [Complex.cosh_neg, show Complex.cosh (2 : ℂ) = (Real.cosh 2 : ℂ) by exact (Complex.ofReal_cosh 2).symm]
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith [Real.one_lt_cosh.2 (show (2 : ℝ) ≠ 0 by norm_num)]
    have hcont : ContinuousAt (fun x : ℂ => 1 + -Complex.cosh (-2 + x)) 0 := by fun_prop
    filter_upwards [hcont.eventually_ne (by simpa using hn)] with x hx
    exact Or.inr ⟨hx, ⟨1, by norm_num⟩⟩
  · rw [show Complex.sinh (1 : ℂ) = (Real.sinh 1 : ℂ) by exact (Complex.ofReal_sinh 1).symm]
    exact ⟨le_of_lt (Real.sinh_pos_iff.2 (by norm_num)), Complex.ofReal_im _⟩

end OSR.Rubi
