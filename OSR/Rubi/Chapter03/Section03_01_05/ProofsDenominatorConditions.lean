module

public import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules001To015OfPowersOfLinearInLog
public import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules039To040OfXPowerAndTwoPowersOfLinearInLogOfXPower
public import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules044To047OfLogOfBinomialPowerAndPowerOfLinearInLogOfXPower
import OSR.FractionalPower.PrincipalValues.Transfer

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 3.1.5 #15, #39 and #47 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Rubi 4.17.3.0 3.1.5 #15, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate with
  id := rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.1.5 #15, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

private theorem logarithmic_partial_fractions (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.conditions
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.body rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.result
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ := hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * t = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.conditions
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.body rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.result
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.integrals := by
  clear lc
  exact logarithmic_partial_fractions I P K

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions_holds_real : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- Partial fractions preserve the common numerator, so the logarithm is never differentiated. -/
theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions_holds_complex : rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| logarithmic_partial_fractions _ _ PowerDerivativeLaws.complex

/-- A noninteger negative logarithm order in the partial-fraction formula. -/
def partialFractionLogSample (s : String) : ℂ := if s = "p" then -(1/2) else 1

theorem rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions_instance_complex :
    (∀ c ∈ rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex partialFractionLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.varyingVariables (Function.update partialFractionLogSample "x" x) rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have : c = .ne (.var "d") (.int 0) := List.mem_singleton.1 hc
    subst c
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, partialFractionLogSample]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hU : ∀ᶠ x : ℂ in 𝓝 1, 1 + Complex.log x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + Complex.log x) 1 from
        continuousAt_const.add (continuousAt_clog (by simp))) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hD : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ≠ 0 :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop) (isOpen_ne.mem_nhds (by norm_num))
    filter_upwards [hX, hU, hD] with x hx hu hd
    norm_num [rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerateDenominatorConditions, rubi03_01_05Rule015PowerOfLinearInLogOfXPowerOverProductOfXAndLinearExpansionNondegenerate,
      partialFractionLogSample, HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, PrincipalDomain.complex,
      FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_one, hx, hu, Complex.slitPlane_ne_zero hx,
      hd, mul_ne_zero (Complex.slitPlane_ne_zero hx) hd]

/-- Rubi 4.17.3.0 3.1.5 #39, with the conditions on its denominators only: only `g (m + 1) ≠ 0` is left. -/
def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate with
  id := rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.1.5 #39, with the conditions on its denominators only"
  conditions := [.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions.conditions
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions.body rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions.result
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions, rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, hbf⟩, hbg⟩ := hF
  have hn2 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * I.ln (f * P.pow x r)) (q + (-1)) :=
    hbg.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + e * I.ln (f * P.pow v r)) hbg.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => f * P.pow v r) (lc.ln _ hbf.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbe.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = P.pow (d + e * I.ln (f * P.pow t r))
    q / (d + e * I.ln (f * P.pow t r)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp2 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W2 at *
  generalize P.pow (d + e * I.ln (f * P.pow t r)) q = W3 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize I.ln (f * P.pow t r) = ln2 at *
  generalize P.pow (g * t) m = W6 at *
  generalize P.pow t n = W7 at *
  generalize P.pow t r = W8 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz7 : d + e * ln2 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions_holds_real : rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- Rubi 4.17.3.0 3.1.5 #47, with the conditions on its denominators only: only `b n (p + 1) ≠ 0` is left. -/
def rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions : CalculusRule := { rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate with
  id := rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.1.5 #47, with the conditions on its denominators only"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions.conditions
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions.body rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions.result
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions, rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬e + f * P.pow x (m) = 0 ∨ P.powDefined (e + f * P.pow x m) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => d * P.pow (e + f * P.pow v m) r) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => e + f * P.pow v m) hbb.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbf0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (d * P.pow (e + f * P.pow t m) r) = ln1 at *
  generalize P.pow (e + f * P.pow t m) r = W3 at *
  generalize I.ln (c * P.pow t n) = ln2 at *
  generalize P.pow t (m + (-1)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : e + f * W5 = z2 at *
  generalize hz6 : a + b * ln2 = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz6
  grind

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions_holds_real : rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end OSR.Rubi
