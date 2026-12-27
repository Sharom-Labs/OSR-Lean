module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Hyperbolic

@[expose] public section
noncomputable section

/-! # Integration by parts for a power of an affine hyperbolic function. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions : CalculusRule := { rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyNondegenerate with
  id := "integration.rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:16"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions.conditions
      rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions.body rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions.result
      rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions, rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.sinh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.sinh (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.sinh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.sinh (c + d * t)) n * (a + b * I.fn UnaryOperation.sinh (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.sinh (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.sinh (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * sh1 = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions_holds_real : rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions_holds_complex : rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule019LinearPowerTimesCoshTimesPowerOfLinearInSinhReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions : CalculusRule := { rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyNondegenerate with
  id := "integration.rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:17"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions.conditions
      rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions.body rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions.result
      rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions, rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.cosh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.cosh (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.cosh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.cosh (c + d * t)) n * (a + b * I.fn UnaryOperation.cosh (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.cosh (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.cosh (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * ch1 = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions_holds_real : rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions_holds_complex : rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule020LinearPowerTimesSinhTimesPowerOfLinearInCoshReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions : CalculusRule := { rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate with
  id := "integration.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:18"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions.conditions
      rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions.body rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions.result
      rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions, rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.tanh (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.tanh (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_tanh_of_cosh_ne_zero fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.tanh (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.tanh (c + d * t)) n * (a + b * I.fn UnaryOperation.tanh (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t) * (I.fn UnaryOperation.cosh (c + d * t))⁻¹)) (n + 1) =
    W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t) * (I.fn UnaryOperation.cosh (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sh1 * ch1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions_holds_real : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions_holds_complex : rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
def rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions : CalculusRule := { rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate with
  id := "integration.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:19"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions.conditions
      rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions.body rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions.result
      rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions, rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.coth (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.coth (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_coth_of_sinh_ne_zero fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.coth (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.coth (c + d * t)) n * (a + b * I.fn UnaryOperation.coth (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t) * (I.fn UnaryOperation.sinh (c + d * t))⁻¹)) (n + 1) =
    W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t) * (I.fn UnaryOperation.sinh (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (ch1 * sh1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions_holds_real : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions_holds_complex : rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions : CalculusRule := { rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate with
  id := "integration.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:20"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions.conditions
      rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions.body rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions.result
      rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions, rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sech_ne _ hb2.self_of_nhds
  have hb30 := fc.tanh_ne _ hb3.self_of_nhds
  have hb40 := fc.sech_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.sech (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.sech (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_sech fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.sech (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.sech (c + d * t)) n * (a + b * I.fn UnaryOperation.sech (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tanh_eq, fc.sech_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.cosh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * ch1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions_holds_real : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions_holds_complex : rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions : CalculusRule := { rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate with
  id := "integration.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:21"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions.conditions
      rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions.body rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions.result
      rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := fc.csch_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csch (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csch (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csch (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.csch (c + d * t)) n * (a + b * I.fn UnaryOperation.csch (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions_holds_real : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions_holds_complex : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
