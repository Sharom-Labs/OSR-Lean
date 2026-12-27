module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRules008To012OfExp
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRules017To018OfExpByReduction
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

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

def rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions : CalculusRule := { rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate with
  id := "integration.rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:8"
  conditions := [.defined (.app1 .ln (.var "F")),
    .ne (.var "n") (.int (-2)),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int (-1))] }

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.conditions
      rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.body
        rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.result
      rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions, rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate, rubi06_07_07Rule008ExpTimesCoshPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hlf1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

def rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions_holds_real :
    rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions_holds_complex :
    rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule008ExpTimesCoshPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)⟩

def rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions : CalculusRule := { rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate with
  id := "integration.rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:17"
  conditions := [.defined (.app1 .ln (.var "F")),
    .ne (.var "n") (.int 2),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 1)] }

theorem rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.conditions
      rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.body
        rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.result
      rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions, rubi06_07_07Rule017ExpTimesSechPowerReductionNondegenerate, rubi06_07_07Rule017ExpTimesSechPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hlf1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sech_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sech (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sech (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 2 := by
    simpa using pow_add_neg_natCast K (n := n) hbc0 2
  have hp2 : P.pow (I.fn UnaryOperation.sech (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sech (d + e * t)) n /
    (I.fn UnaryOperation.sech (d + e * t)) ^ 1 := by
    simpa using pow_add_neg_natCast K (n := n) hbc0 1
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.sech_eq] at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.cosh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_ch1 : ch1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

def rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions_holds_real :
    rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions_holds_complex :
    rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule017ExpTimesSechPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)⟩

def rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions : CalculusRule := { rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate with
  id := "integration.rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:18"
  conditions := [.defined (.app1 .ln (.var "F")),
    .ne (.var "n") (.int 2),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 1)] }

theorem rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.conditions
      rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.body
        rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.result
      rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions, rubi06_07_07Rule018ExpTimesCschPowerReductionNondegenerate, rubi06_07_07Rule018ExpTimesCschPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hlf1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csch_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csch (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csch (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 2 := by
    simpa using pow_add_neg_natCast K (n := n) hbc0 2
  have hp2 : P.pow (I.fn UnaryOperation.csch (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.csch (d + e * t)) n /
    (I.fn UnaryOperation.csch (d + e * t)) ^ 1 := by
    simpa using pow_add_neg_natCast K (n := n) hbc0 1
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.csch_eq] at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.fn UnaryOperation.sinh (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  have hbc_sh1 : sh1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : e ^ 2 * (n + -2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + -1 = w2 at *
  generalize hw3 : n + -2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

def rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions_holds_real :
    rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions_holds_complex :
    rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule018ExpTimesCschPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)⟩

end OSR.Rubi
