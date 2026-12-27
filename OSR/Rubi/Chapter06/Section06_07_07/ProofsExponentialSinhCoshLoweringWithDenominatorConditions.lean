module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section
noncomputable section

/-! # Exponentials times shifted hyperbolic powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private theorem pow_add_neg_natCast {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) {z n : 𝕜} (hz : z ≠ 0) (k : ℕ) :
    P.pow z (n + -(k : 𝕜)) = P.pow z n / z ^ k := by
  rw [K.pow_eq_pow_mul_of_eq_add_nat hz n (n + -(k : 𝕜)) k (by ring)]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hz)).symm

def rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions : CalculusRule := { rubi06_07_07Rule003ExpTimesSinhPowerReduction with
  id := "integration.rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:3"
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)] }

theorem rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions.conditions
      rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions.body rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions.result
      rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions, rubi06_07_07Rule003ExpTimesSinhPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n /
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 1 := by
    simpa using pow_add_neg_natCast K (n := n) hb30 1
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n /
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 2 := by
    simpa using pow_add_neg_natCast K (n := n) hb30 2
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions_holds_real : rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions_holds_complex : rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule003ExpTimesSinhPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

def rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions : CalculusRule := { rubi06_07_07Rule004ExpTimesCoshPowerReduction with
  id := "integration.rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:4"
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)] }

theorem rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions.conditions
      rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions.body rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions.result
      rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions, rubi06_07_07Rule004ExpTimesCoshPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul
    _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n /
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 := by
    simpa using pow_add_neg_natCast K (n := n) hb30 1
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n /
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 := by
    simpa using pow_add_neg_natCast K (n := n) hb30 2
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions_holds_real : rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions_holds_complex : rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule004ExpTimesCoshPowerReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
