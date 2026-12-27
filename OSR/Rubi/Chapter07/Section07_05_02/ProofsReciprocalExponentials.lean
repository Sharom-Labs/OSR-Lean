module

public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
import OSR.FractionalPower.ComplexArccosh
import OSR.MappingEvidence.InverseFunctions
import OSR.Toolkit.ExponentialInverseHyperbolic

@[expose] public section

/-! # Exponentials of reciprocal inverse hyperbolic functions at unrestricted powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem complex_exp_mem_slit_of_inverse {z v : ℂ} {sign : ℝ}
    (h : z = (Complex.exp v + sign * (Complex.exp v)⁻¹) / 2)
    (hreal : z.im = 0 → v.im = 0) : Complex.exp v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hw : (Complex.exp v).im = 0
  · left
    have hW : ((Complex.exp v).re : ℂ) = Complex.exp v := by
      apply Complex.ext <;> simp [hw]
    have hz : z.im = 0 := by
      rw [h, ← hW]
      norm_cast
    rw [Complex.exp_re, hreal hz, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · exact Or.inr hw

private theorem exp_arcsinh_slit {z : ℂ} (hz : FieldInterpretation.complex.fnDefined .arcsinh z) :
    Complex.exp (ComplexFunctions.arcsinh z) ∈ Complex.slitPlane := by
  apply complex_exp_mem_slit_of_inverse (sign := -1) (z := z)
  · have h : Complex.sinh (ComplexFunctions.arcsinh z) = z :=
      InverseFunctionValueLaws.complex.sinh_arcsinh z hz
    simpa only [Complex.sinh, Complex.exp_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      sub_eq_add_neg] using h.symm
  · intro hi
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    rw [← he, OSR.MappingEvidence.arcsinh_ofReal]
    exact Complex.ofReal_im _

private theorem exp_arccosh_slit {z : ℂ} (hz : z - 1 ∈ Complex.slitPlane) :
    Complex.exp (ComplexFunctions.arccosh z) ∈ Complex.slitPlane := by
  apply complex_exp_mem_slit_of_inverse (sign := 1) (z := z)
  · simpa only [Complex.cosh, Complex.exp_neg, Complex.ofReal_one, one_mul] using
      (ComplexArccosh.cosh_arccosh z).symm
  · intro hi
    have hh : 1 ≤ z.re := by
      rw [Complex.mem_slitPlane_iff] at hz
      simp [Complex.sub_re, Complex.sub_im, hi] at hz
      linarith
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    rw [← he, ComplexArccosh.arccosh_ofReal hh]
    exact Complex.ofReal_im _

private theorem real_exp_pow_unrestricted (v p : ℝ) :
    PowerExtension.real.powDefined (Real.exp v) p ∧
      PowerExtension.real.pow (Real.exp v) p = Real.exp (p * v) := by
  refine ⟨Or.inl (Real.exp_pos _), ?_⟩
  change (Real.exp v) ^ p = _
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

private theorem complex_exp_pow_unrestricted {v : ℂ} (hl : Complex.log (Complex.exp v) = v)
    (hs : Complex.exp v ∈ Complex.slitPlane) (p : ℂ) :
    PowerExtension.complex.powDefined (Complex.exp v) p ∧
      PowerExtension.complex.pow (Complex.exp v) p = Complex.exp (p * v) := by
  refine ⟨Or.inl hs, ?_⟩
  change (Complex.exp v) ^ p = _
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hl, mul_comm]

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.pow (.var "u") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.pow (.var "u") (.int (-1)))) (.int 2)))) (.var "n")))]
    conditions := [] }

private theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (hc : ArccoshDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arccosh z →
      P.powDefined (I.exp (I.fn .arccosh z)) n ∧
      P.pow (I.exp (I.fn .arccosh z)) n = I.exp (n * I.fn .arccosh z)) :
    rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent, rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨hr, hr2, _⟩ := hc.root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arccosh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real ArccoshDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arcosh z) n

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex :=
  rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.complex ArccoshDerivativeLaws.complex
    (ExponentialOfInverseHyperbolicLaws.complexWithHeads _) fun z n h =>
      complex_exp_pow_unrestricted (by rw [(ComplexArccosh.exp_arccosh z).1]; rfl)
        (exp_arccosh_slit h) n

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .root (.app2 .add (.int 1) (.pow (.pow (.var "u") (.int (-1))) (.int 2))) (.int 2))) (.var "n")))]
    conditions := [] }

private theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arcsinh z →
      P.powDefined (I.exp (I.fn .arcsinh z)) n ∧
      P.pow (I.exp (I.fn .arcsinh z)) n = I.exp (n * I.fn .arcsinh z)) :
    rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent, rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨hr, _⟩ := ic.arcsinh_root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arcsinh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arsinh z) n

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex :=
  rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    (ExponentialOfInverseHyperbolicLaws.complexWithHeads _) fun z n h => by
      have he : Complex.exp (ComplexFunctions.arcsinh z) = z + ComplexFunctions.sqrt (1 + z ^ 2) :=
        (ExponentialOfInverseHyperbolicLaws.complexWithHeads _).arcsinh z h
      exact complex_exp_pow_unrestricted (by rw [he]; exact (OSR.MappingEvidence.arcsinh_eq_log z).symm)
        (exp_arcsinh_slit h) n

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.pow (.var "u") (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.pow (.var "u") (.int (-1)))) (.int 2)))) (.var "n"))))]
    conditions := [] }

private theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (hc : ArccoshDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arccosh z →
      P.powDefined (I.exp (I.fn .arccosh z)) n ∧
      P.pow (I.exp (I.fn .arccosh z)) n = I.exp (n * I.fn .arccosh z)) :
    rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent, rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hm, hu, hf⟩ := hF
  obtain ⟨hr, hr2, _⟩ := hc.root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arccosh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real ArccoshDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arcosh z) n

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex :=
  rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.complex ArccoshDerivativeLaws.complex
    (ExponentialOfInverseHyperbolicLaws.complexWithHeads _) fun z n h =>
      complex_exp_pow_unrestricted (by rw [(ComplexArccosh.exp_arccosh z).1]; rfl)
        (exp_arccosh_slit h) n

/-- Rewrite the exponential as a radical power without testing the exponent for integrality. -/
def rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent : CalculusRule :=
  { rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting with
    id := "integration.rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent"
    description := "Use the principal radical base for every exponent"
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.pow (.var "u") (.int (-1))) (.app2 .root (.app2 .add (.int 1) (.pow (.pow (.var "u") (.int (-1))) (.int 2))) (.int 2))) (.var "n"))))]
    conditions := [] }

private theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arcsinh z →
      P.powDefined (I.exp (I.fn .arcsinh z)) n ∧
      P.pow (I.exp (I.fn .arcsinh z)) n = I.exp (n * I.fn .arcsinh z)) :
    rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env _ t hF
  simp [rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent, rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  simp only [K.pow_neg_one, K.pow_two] at hF ⊢
  obtain ⟨hm, hu, hf⟩ := hF
  obtain ⟨hr, _⟩ := ic.arcsinh_root _ hf
  obtain ⟨hP, he⟩ := hpow _ (env "n") hf
  rw [X.arcsinh _ hf] at hP he
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [he] at hΦ

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_real : rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .real :=
  rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    (ExponentialOfInverseHyperbolicLaws.realWithHeads _) fun z n _ => real_exp_pow_unrestricted (Real.arsinh z) n

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_complex : rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent.HoldsForAllExponents .complex :=
  rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingForEveryExponent_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    (ExponentialOfInverseHyperbolicLaws.complexWithHeads _) fun z n h => by
      have he : Complex.exp (ComplexFunctions.arcsinh z) = z + ComplexFunctions.sqrt (1 + z ^ 2) :=
        (ExponentialOfInverseHyperbolicLaws.complexWithHeads _).arcsinh z h
      exact complex_exp_pow_unrestricted (by rw [he]; exact (OSR.MappingEvidence.arcsinh_eq_log z).symm)
        (exp_arcsinh_slit h) n

end OSR.Rubi
