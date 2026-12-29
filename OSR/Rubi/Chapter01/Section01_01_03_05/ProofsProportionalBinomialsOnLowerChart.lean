module

public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsAffineThreeBinomialExpansionsWithoutOrderSelectors
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

/-! # A negative proportional scale on the lower chart

For `U=a+b*x^n` and `V=-U`, the logarithm of `V` is the sum of the principal
logarithms of `-1` and `U` on the lower half-plane of `U`. On the other half
plane the sum is too large by `2πi`. No condition on the fixed coefficients
alone can distinguish these two charts when both meet the source domain.

Use the written logarithm branch without adding any condition head: the
expression `M/M`, where `M=√(-U)+√(-1)√U`, is one on the lower chart and
undefined on the upper chart, where `M=0`. The two varying roots and the
scalar divisor make this an explicit restriction of the source domain.
The residual integrand and the result are left unchanged.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem neg_cpow_on_lower {u q : ℂ} (hu : u.im < 0) : (-u) ^ q = (-1 : ℂ) ^ q * u ^ q := by
  have h0 : u ≠ 0 := by rintro rfl; exact lt_irrefl _ hu
  have hlog := Complex.log_mul (x := -1) (y := u) (by norm_num) h0 (by
    rw [Complex.arg_neg_one]
    exact ⟨by linarith [Complex.neg_pi_lt_arg u, Real.pi_pos], by linarith [Complex.arg_neg_iff.2 hu]⟩)
  simp only [neg_mul, one_mul] at hlog
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr h0), Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero h0, hlog, add_mul, Complex.exp_add]

private theorem sqrt_mask_vanishes_on_upper {u : ℂ} (hu : 0 < u.im) :
    ComplexFunctions.sqrt (-u) + ComplexFunctions.sqrt (-1) * ComplexFunctions.sqrt u = 0 := by
  have h0 : u ≠ 0 := by rintro rfl; exact lt_irrefl _ hu
  have hlog : Complex.log (-u) + Real.pi * Complex.I = Complex.log u := by
    apply Complex.ext
    · simp [Complex.log_re, Complex.mul_re]
    · simp [Complex.log_im, Complex.mul_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]
  have h1 : ComplexFunctions.sqrt (-u) = Complex.exp (Complex.log (-u) / 2) := by
    simp [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr h0), div_eq_mul_inv]
  have h2 : ComplexFunctions.sqrt (-1) = Complex.exp (Real.pi * Complex.I / 2) := by
    simp [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one, div_eq_mul_inv]
  have h3 : ComplexFunctions.sqrt u = Complex.exp (Complex.log u / 2) := by
    simp [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero h0, div_eq_mul_inv]
  rw [h1, h2, h3, ← hlog, add_div, ← Complex.exp_add]
  rw [show (Real.pi : ℂ) * Complex.I / 2 + (Complex.log (-u) / 2 + Real.pi * Complex.I / 2) =
    Complex.log (-u) / 2 + Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

def proportionalFirstBase : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (Toolkit.xPowerN))
def proportionalLowerMask : Expr :=
  .app2 .add (.app2 .root (.app2 .mul (.int (-1)) proportionalFirstBase) (.int 2))
    (.app2 .mul (.app2 .root (.int (-1)) (.int 2)) (.app2 .root proportionalFirstBase (.int 2)))

/-- The original proportional antiderivative on the negative unit scale's lower chart. -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseOnLowerChart : CalculusRule :=
  { rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale with
    id := rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.id ++ "OnLowerChart"
    legacyId := rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.legacyId
    body := .app2 .mul (.app2 .div proportionalLowerMask proportionalLowerMask)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body
    conditions := [.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")),
      .ne (.var "b") (.int 0), .eq (.var "d") (.app2 .mul (.int (-1)) (.var "b"))] }

local notation "R" => rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseOnLowerChart

set_option maxHeartbeats 1000000 in
/-- The branch-restricted source has the written proportional antiderivative. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseOnLowerChart_holds_complex :
    (R).HoldsForAllExponents .complex := by
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain]
  intro env hc t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseOnLowerChart, rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, proportionalLowerMask, proportionalFirstBase,
    Toolkit.quotientDByBPowerQ, Toolkit.quotientOfVariables, Toolkit.binomialPowerPPlusQTimesBinomialPowerR,
    Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, assignmentWithIntegralValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    Expr.closed, PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex,
    intValue_complex_two, intValue_complex_neg_one, Complex.cpow_neg_one] at hc hF ⊢
  obtain ⟨hrel, hb, hd⟩ := hc
  have hcd : env "c" = -env "a" := mul_left_cancel₀ hb (by rw [hd] at hrel; linear_combination hrel)
  have hdb : env "d" * (env "b")⁻¹ = -1 := by rw [hd, neg_mul, mul_inv_cancel₀ hb]
  let U (v : ℂ) := env "a" + env "b" * v ^ env "n"
  have lower : ∀ᶠ v in 𝓝 t, (U v).im < 0 := by
    filter_upwards [hF.1.1.1.2, hF.1.1.2.2, hF.1.2] with v hm hp hn
    rw [← neg_add_rev] at hm hn
    change (-U v) ∈ Complex.slitPlane ∨ -U v = 0 at hm
    change U v ∈ Complex.slitPlane ∨ U v = 0 at hp
    change ComplexFunctions.sqrt (-U v) + ComplexFunctions.sqrt (-1) * ComplexFunctions.sqrt (U v) ≠ 0 at hn
    have hne : U v ≠ 0 := fun h => hn (by simp [h, (complex_sqrt_eq_zero _).2])
    rcases lt_trichotomy (U v).im 0 with h | h | h
    · exact h
    · have h1 := (Complex.mem_slitPlane_iff.1 (hp.resolve_right hne)).resolve_right (not_ne_iff.mpr h)
      have h2 := (Complex.mem_slitPlane_iff.1 (hm.resolve_right (neg_ne_zero.mpr hne))).resolve_right (by simp [h])
      have : 0 < -(U v).re := by simpa using h2
      linarith
    · exact False.elim (hn (sqrt_mask_vanishes_on_upper h))
  have hS (v : ℂ) : env "c" + env "d" * v ^ env "n" = -U v := by simp [U, hcd, hd, add_comm]
  refine ⟨⟨⟨hF.2.1.1.1, lower.mono fun v hv => .inl (Complex.mem_slitPlane_iff.2 (.inr hv.ne))⟩, hF.2.2⟩, ?_⟩
  intro Φ hΦ
  refine ⟨⟨hb, hd ▸ neg_ne_zero.mpr hb, hb⟩, ?_⟩
  have hu := lower.self_of_nhds
  have hn : U t ≠ 0 := fun h => by simp [h] at hu
  convert hΦ.const_mul ((env "d" * (env "b")⁻¹)^env "q") using 1
  rw [hdb, hS, neg_cpow_on_lower hu, Complex.cpow_add _ _ hn, div_self hF.1.2.self_of_nhds, one_mul]
  ring

private theorem sqrt_mask_nonzero_on_lower {u : ℂ} (hu : u.im < 0) :
    ComplexFunctions.sqrt (-u) + ComplexFunctions.sqrt (-1) * ComplexFunctions.sqrt u ≠ 0 := by
  have hn : u ≠ 0 := fun h => by simp [h] at hu
  rw [show ComplexFunctions.sqrt (-u) = ComplexFunctions.sqrt (-1) * ComplexFunctions.sqrt u from neg_cpow_on_lower hu,
    ← two_mul]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (fun h => by simpa using (complex_sqrt_eq_zero _).1 h)
    (fun h => hn ((complex_sqrt_eq_zero _).1 h)))

/-- Nonintegral `q` and scale `-1` in the printed formula at a lower-chart point. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseOnLowerChart_instance_complex :
    let env : String → ℂ := fun k => if k = "c" ∨ k = "d" ∨ k = "p" then -1 else
      if k = "q" then -3 / 2 else if k = "e" then 2 else 1
    (∀ c ∈ (R).conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex (R).varyingVariables
      (Function.update env "x" (-Complex.I)) (R).body := by
  have hm := sqrt_mask_nonzero_on_lower (u := 1 - Complex.I) (by norm_num [Complex.sub_im])
  norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseOnLowerChart,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, proportionalLowerMask, proportionalFirstBase,
    Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    FieldInterpretation.complex, PowerExtension.complex, intValue_complex_two, Function.update,
    Complex.cpow_one, Complex.mem_slitPlane_iff, Complex.add_im, Complex.add_re, Complex.ext_iff, sub_eq_add_neg] at hm ⊢
  exact hm

end OSR.Rubi
