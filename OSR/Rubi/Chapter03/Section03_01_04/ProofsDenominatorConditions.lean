module

public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule023OfLinearPowerAndPowerOfLinearInLogOfXPowerAndXByExpansion
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule025OfBinomialPowerAndPowerOfLinearInLogOfXPowerAndXByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 3.1.4 #14, #23 and #25 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
open OSR OSR.Calculus OSR.FractionalPower
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.1.4 #14, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate with
  id := "integration.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:9"
  description := "Rubi 4.17.3.0 3.1.4 #14, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.conditions
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.body rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.result
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + r) :=
    (hba.and hbe).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + r) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbew := al.ne_zero _ _ hbe.self_of_nhds
  have hp1 : P.pow t (m + r) = P.pow t m * P.pow t r := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + r) hba.self_of_nhds hbe.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + r) = W2 at *
  generalize P.pow t m = W3 at *
  generalize P.pow t r = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz6 : d + e * W4 = z6 at *
  field_simp
  subst hz4 hz6
  grind

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions_holds_real : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

/-- Rubi 4.17.3.0 3.1.4 #23, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate with
  id := "integration.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:17"
  description := "Rubi 4.17.3.0 3.1.4 #23, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.conditions
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.body rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.result
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * t) (q + 1) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_real : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

/-- Rubi 4.17.3.0 3.1.4 #25, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate with
  id := "integration.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:18"
  description := "Rubi 4.17.3.0 3.1.4 #25, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.conditions
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.result
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

/-- The logarithm is taken at the stationary value −1, and the log weight has order −1/2. -/
def expansionLogSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "b" ∨ s = "n" then 0
  else if s = "p" ∨ s = "q" then -(1 / 2) else if s = "m" then 1 / 2 else 1

private theorem expansionLogSample_near : ∀ᶠ x : ℂ in 𝓝 1,
    x ∈ Complex.slitPlane ∧ 1 + x ∈ Complex.slitPlane := by
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have hD : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop)
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  exact hX.and hD

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions_holds_complex : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions_instance_complex :
    (∀ c ∈ rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex expansionLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.varyingVariables (Function.update expansionLogSample "x" x) rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, expansionLogSample]
  · filter_upwards [expansionLogSample_near] with x ⟨hx, hd⟩
    norm_num [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, expansionLogSample,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      Complex.cpow_zero, Complex.cpow_one, hx, hd, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hd]

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_complex : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_instance_complex :
    (∀ c ∈ rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex expansionLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.varyingVariables (Function.update expansionLogSample "x" x) rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, expansionLogSample]
  · filter_upwards [expansionLogSample_near] with x ⟨hx, hd⟩
    norm_num [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, expansionLogSample,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      Complex.cpow_zero, Complex.cpow_one, hx, hd, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hd]

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_complex : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions_instance_complex :
    (∀ c ∈ rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex expansionLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.varyingVariables (Function.update expansionLogSample "x" x) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, expansionLogSample]
  · filter_upwards [expansionLogSample_near] with x ⟨hx, hd⟩
    norm_num [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerateDenominatorConditions, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, expansionLogSample,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      Complex.cpow_zero, Complex.cpow_one, hx, hd, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hd]

end OSR.Rubi
