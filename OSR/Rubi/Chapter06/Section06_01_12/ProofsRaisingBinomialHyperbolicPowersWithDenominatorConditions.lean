module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule045XPowerTimesPowerOfSinhOfBinomialReduction
public import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule046XPowerTimesPowerOfCoshOfBinomialReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Binomial hyperbolic power recurrences with only their denominator conditions. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions : CalculusRule := { rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate with
  id := "integration.rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.conditions
      rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.body rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.result
      rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions, rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div
    (f := fun v => I.fn UnaryOperation.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p * (I.fn UnaryOperation.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_real : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_complex : rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule045XPowerTimesPowerOfSinhOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

def rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions : CalculusRule := { rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate with
  id := "integration.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:42"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.conditions
      rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.body rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.result
      rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions, rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add (((K.hasDerivAt_comp_div
    (f := fun v => I.fn UnaryOperation.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p * (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p * (I.fn UnaryOperation.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn UnaryOperation.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_real : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_complex : rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
